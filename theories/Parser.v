From ExtLib Require Export
     Applicative
     OptionMonad
     Reducible.
From HTTP Require Export
     Encode.
From Parsec Require Export
     Core.
From Coq Require Import
     String.
Export
  ApplicativeNotation.

(** https://www.rfc-editor.org/rfc/rfc3986.html#section-2.1 *)
Definition parsePctEncoded : parser string :=
  liftA2 String (expect "%"%char)
         (string_of_list_ascii <$> manyN 2 (satisfy ishexdig)).

(** https://www.rfc-editor.org/rfc/rfc3986.html#section-2.3 *)
Definition isunreserved (a : ascii) : bool :=
  isalpha a ||| isdigit a ||| in_string "-._~" a.

Definition issubdelims : ascii -> bool :=
  in_string "!$&'()*+,;=".

Fixpoint expectString (s : string) : parser string :=
  match s with
  | "" => ret ""
  | String a s' => liftA2 String (expect a) (expectString s')
  end.

(** https://www.rfc-editor.org/rfc/rfc3986.html#section-3.1 *)
Definition parseScheme : parser http_scheme :=
  s <- string_of_list_ascii <$> until ":"%char;;
  ret (match s with
       | "http"  => Scheme__HTTP
       | "https" => Scheme__HTTPS
       | _       => Scheme s
       end).

(** https://www.rfc-editor.org/rfc/rfc3986.html#section-3.2 *)
Definition parseUserinfo : parser (option string) :=
  maybe (i <- concat "" <$>
                    (many (flip String "" <$> satisfy
                                (fun a => isunreserved a ||| issubdelims a
                                                    ||| (a =? ":")%char)
                                <|> parsePctEncoded));;
         expect "@"%char;;
         ret i).

Definition parseRegName : parser string :=
  concat "" <$>
         many (flip String "" <$>
                    satisfy (fun a => isunreserved a ||| issubdelims a)
                    <|> parsePctEncoded).

Definition parseHost : parser string :=
  (* TODO: IP-literal and IPv4address *)
  parseRegName.

Definition parsePort : parser (option N) :=
  maybe $ firstExpect ":"%char parseDec.

Definition parseAuthority : parser authority :=
  liftA2 Authority parseUserinfo parseHost <*> parsePort.

(** https://www.rfc-editor.org/rfc/rfc3986.html#section-3.3 *)
Definition parsePchar : parser string :=
  flip String "" <$>
       satisfy (fun a => isunreserved a ||| issubdelims a ||| in_string ":@" a)
       <|> parsePctEncoded.

(** https://www.rfc-editor.org/rfc/rfc5234.html#appendix-B.1 *)
Definition isvchar (a : ascii) : bool :=
  (("033" <=? a) &&& (a <=? "126"))%char.

(** https://httpwg.org/http-core/draft-ietf-httpbis-semantics-latest.html#rfc.section.4.1 *)
Definition parseAbsolutePath : parser path :=
  firstExpect "/"%char $
              concat "" <$>
              many (parsePchar <|> firstExpect "/"%char (ret "/")).

Definition parseQuery : parser (option query) :=
  maybe $
        firstExpect "?"%char
        (concat "" <$> many (parsePchar
                               <|> flip String "" <$> satisfy (in_string "/?"))).

Definition parseAbsoluteURI : parser absolute_uri :=
  liftA2 URI parseScheme (expectString "://";; parseAuthority)
         <*> parseAbsolutePath <*> parseQuery.

(** https://httpwg.org/http-core/draft-ietf-httpbis-semantics-latest.html#rfc.section.5.7.4 *)
Definition isobstext (a : ascii) : bool :=
  (("128" <=? a) &&& (a <=? "255"))%char.

(** https://httpwg.org/http-core/draft-ietf-httpbis-semantics-latest.html#rfc.section.5.4.4 *)
Definition parseFieldVchar : parser ascii :=
  satisfy $ fun a => isvchar a ||| isobstext a.

Definition parseFieldValue : parser field_value :=
  string_of_list_ascii <$> (many $ parseSP <|> parseHTAB <|> parseFieldVchar).

(** https://httpwg.org/http-core/draft-ietf-httpbis-semantics-latest.html#rfc.section.5.7.2 *)
Definition istchar (a : ascii) : bool :=
  isalpha a ||| isdigit a ||| in_string "!#$%&'*+-.^_`|~" a.

Definition parseToken : parser string :=
  string_of_list_ascii <$> many1 (satisfy istchar).

(** https://httpwg.org/http-core/draft-ietf-httpbis-semantics-latest.html#rfc.section.5.7.3 *)
Definition parseOWS : parser string :=
  string_of_list_ascii <$> many (parseSP <|> parseHTAB).

Definition parseBWS : parser string := parseOWS.

(** https://httpwg.org/http-core/draft-ietf-httpbis-semantics-latest.html#rfc.section.5.7.4 *)
Definition isqdtext (a : ascii) : bool :=
  ((a =? "009") ||| (a =? " ") ||| (a =? "033") |||
                (("035" <=? a) &&& (a <=? "091")) |||
                (("093" <=? a) &&& (a <=? "126")) ||| isobstext a)%char.

Definition parseQdtext : parser string :=
  flip String "" <$> satisfy isqdtext.

Definition parseQuotedPair : parser string :=
  liftA2 String (expect "\"%char) $
         flip String "" <$> (parseHTAB <|> parseSP <|> satisfy isvchar).

Definition parseQuotedString : parser string :=
  liftA2 String parseDQUOTE $
         liftA2 append (concat "" <$> many (parseQdtext <|> parseQuotedPair)) $
         flip String "" <$> parseDQUOTE.

(** https://httpwg.org/http-core/draft-ietf-httpbis-semantics-latest.html#rfc.section.7.9.3.2 *)
Definition isetagc (a : ascii) : bool :=
  ((a =? "033") ||| ("035" <=? a) &&& (a <=? "126") ||| isobstext a)%char.

Definition parseEntityTag : parser field_value :=
  liftA2 append
         (weak <- maybe (expectString "W/");;
          match weak with
          | Some w => ret w
          | None   => ret ""
          end)
         (liftA2 String parseDQUOTE $
                 liftA2 append (string_of_list_ascii
                                  <$> (many $ satisfy isetagc)) $
                 flip String "" <$> parseDQUOTE).

Definition parseCSV {T} (p : parser T) : parser (list T) :=
  liftA2 cons p $ many (parseOWS;; firstExpect ","%char (parseOWS;; p)).

(** https://httpwg.org/http-core/draft-ietf-httpbis-messaging-latest.html#rfc.section.2.3 *)
Definition parseVersion : parser http_version :=
  expectString "HTTP/";;
  liftA2 Version parseDec (firstExpect "."%char parseDec).

(** https://httpwg.org/http-core/draft-ietf-httpbis-messaging-latest.html#rfc.section.3 *)
Definition parseMethod : parser request_method :=
  s <- parseToken;;
  ret (match s with
       | "GET"     => Method__GET
       | "HEAD"    => Method__HEAD
       | "POST"    => Method__POST
       | "PUT"     => Method__PUT
       | "DELETE"  => Method__DELETE
       | "CONNECT" => Method__CONNECT
       | "OPTIONS" => Method__OPTIONS
       | "TRACE"   => Method__TRACE
       | s         => Method s
       end).

Definition parseTarget : parser request_target :=
  liftA2 RequestTarget__Origin parseAbsolutePath parseQuery <|>
  RequestTarget__Absolute <$> parseAbsoluteURI <|>
  RequestTarget__Authority <$> parseAuthority <|>
  firstExpect "*"%char (ret RequestTarget__Asterisk).

Definition parseRequestLine : parser request_line :=
  liftA2 RequestLine parseMethod (parseSP;; parseTarget) <*>
         (parseSP;; parseVersion).

(** https://httpwg.org/http-core/draft-ietf-httpbis-messaging-latest.html#rfc.section.4 *)
Definition parseStatusCode : parser status_code :=
  d3 <- manyN 3 (satisfy isdigit);;
  match evalStateT parseDec d3 with
  | inl e => raise e
  | inr n => ret n
  end.

Definition parsePhrase : parser (option reason_phrase) :=
  maybe $ string_of_list_ascii
        <$> many1 (parseHTAB <|> parseSP
                             <|> satisfy (fun a => isvchar a ||| isobstext a)).

Definition parseStatusLine : parser status_line :=
  liftA2 Status parseVersion (parseSP;; parseStatusCode)
         <*> (parseSP;; parsePhrase).

(** https://httpwg.org/http-core/draft-ietf-httpbis-messaging-latest.html#rfc.section.5 *)
Definition parseFieldLine : parser (field_line id) :=
  liftA2 Field parseToken $
         firstExpect ":"%char
         (parseOWS;;
          v <- parseFieldValue;;
          parseOWS;;
          ret v).

(** https://httpwg.org/http-core/draft-ietf-httpbis-messaging-latest.html#rfc.section.2.1 *)
Definition parseFieldLines : parser (list (field_line id)) :=
  many (l <- parseFieldLine;; parseCRLF;; ret l).

Record chunk_ext :=
  ChunkExt {
      chunk_ext__name : string;
      chunk_ext__val  : option string
    }.

(** https://httpwg.org/http-core/draft-ietf-httpbis-messaging-latest.html#rfc.section.7.1 *)
Definition parseChunkExt1 : parser chunk_ext :=
  parseBWS;;
  firstExpect ";"%char
  (parseBWS;;
   liftA2 ChunkExt parseToken
          (maybe
             (parseBWS;;
              firstExpect ";"%char
              (parseToken <|> parseQuotedString)))).

Definition parseChunkExt : parser (list chunk_ext) :=
  many parseChunkExt1.

Definition parseLastChunk : parser unit :=
  many1 (expect "0"%char);;
  maybe parseChunkExt;;
  parseCRLF.

Definition parseChunk : parser string :=
  n <- guard (negb ∘ Nat.eqb O) (N.to_nat <$> parseHex);;
  maybe parseChunkExt;;
  parseCRLF;;
  cs <- manyN n anyToken;;
  parseCRLF;;
  ret (string_of_list_ascii cs).

Definition parseChunkedBody : parser string :=
  catch
    (data <- concat "" <$> many parseChunk;;
     parseLastChunk;;
     parseFieldLines;;
     parseCRLF;;
     ret data)
    (fun e => parseChunk;; raise e).

(** https://httpwg.org/http-core/draft-ietf-httpbis-messaging-latest.html#rfc.section.6 *)
Definition isFieldName {exp_} (n : field_name) (f : field_line exp_) : bool :=
  (fold (String ∘ tolower) "" (field__name f) =?
   fold (String ∘ tolower) "" n)%string.

Definition findField {exp_} (n : field_name) (fs : list (field_line exp_))
  : option (exp_ field_value) :=
  field__value <$> find (isFieldName n) fs.

Definition findFields {exp_} (n : field_name) (fs : list (field_line exp_))
  : list (exp_ field_value) :=
  List.map field__value (List.filter (isFieldName n) fs).

Fixpoint replaceContentLength (seen : bool) (v : field_value)
  (fs : list (field_line id)) : list (field_line id) :=
  match fs with
  | [] => []
  | f :: fs' =>
    if isFieldName "Content-Length" f
    then if seen
         then replaceContentLength true v fs'
         else Field "Content-Length" v :: replaceContentLength true v fs'
    else f :: replaceContentLength seen v fs'
  end.

Definition parseDec1 : parser N :=
  guard isdigit peek;;
  parseDec.

Definition parseContentLengthValue : parser (list N) :=
  parseOWS;;
  ns <- parseCSV parseDec1;;
  parseOWS;;
  ret ns.

Fixpoint collectContentLengths (cls : list field_value) : option (list N) :=
  match cls with
  | [] => Some []
  | v :: cls' =>
    match parse parseContentLengthValue v, collectContentLengths cls' with
    | inr (ns, ""), Some ns' => Some (List.app ns ns')
    | _, _ => None
    end
  end.

Definition resolveContentLength (fs : list (field_line id))
  : string + (list (field_line id) * option N) :=
  let cls : list field_value := findFields "Content-Length" fs in
  match cls with
  | [] => inr (fs, None)
  | _ :: _ =>
    match collectContentLengths cls with
    | Some (n :: rest) =>
      if List.forallb (N.eqb n) rest
      then inr (replaceContentLength false (N_to_string n) fs, Some n)
      else inl "Conflicting Content-Length."%string
    | _ =>
      inl "Content-Length not a number."%string
    end
  end.

Definition parseTransferCoding : parser string :=
  parseOWS;;
  t <- parseToken;;
  parseOWS;;
  ret (fold (String ∘ tolower) "" t).

Definition parseBody (fs : list (field_line id))
  : parser (list (field_line id) * option message_body) :=
  match findFields "Transfer-Encoding" fs, findFields "Content-Length" fs with
  | _ :: _, _ :: _ =>
    raise $ Some "Transfer-Encoding and Content-Length cannot both be present."
  | [te], [] =>
    match parse parseTransferCoding te with
    | inr (coding, "") =>
      if (coding =? "chunked")%string
      then pair fs ∘ Some <$> parseChunkedBody
      else raise $ Some $ "Unknown transfer encoding " ++ to_string te
    | _ =>
      raise $ Some $ "Unknown transfer encoding " ++ to_string te
    end
  | _ :: _ :: _, [] =>
    raise $ Some "Multiple Transfer-Encoding fields are not supported."
  | [], _ =>
    match resolveContentLength fs with
    | inl err => raise (Some err)
    | inr (fs', None) => ret (fs', None)
    | inr (fs', Some n) =>
      pair fs' ∘ Some ∘ string_of_list_ascii <$>
           manyN (N.to_nat n) anyToken
    end
  end%string.

(** https://httpwg.org/http-core/draft-ietf-httpbis-messaging-latest.html#rfc.section.2.1 *)
Definition parseRequest : parser (http_request id) :=
  l <- parseRequestLine;;
  parseCRLF;;
  f <- parseFieldLines;;
  parseCRLF;;
  '(f', b) <- parseBody f;;
  ret (Request l f' b).

(** https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3 *)
Definition isNoBodyStatus (c : status_code) : bool :=
  (((100 <=? c) &&& (c <? 200)) ||| (c =? 204) ||| (c =? 304))%N.

Definition dropFramingFields (fs : list (field_line id)) : list (field_line id) :=
  List.filter (fun f => negb (isFieldName "Content-Length" f |||
                              isFieldName "Transfer-Encoding" f)) fs.

Definition parseResponse : parser (http_response id) :=
  l <- parseStatusLine;;
  parseCRLF;;
  f <- parseFieldLines;;
  parseCRLF;;
  '(f', b) <-
    (if isNoBodyStatus (status__code l)
     then ret (dropFramingFields f, None)
     else parseBody f);;
  ret (Response l f' b).

Definition parseJres : parser IR :=
  encode <$> parseResponse.
