From HTTP Require Import
     Codec
     Gen
     Semantics.

Goal parse parseRequest ("GET /pub/WWW/TheProject.html HTTP/1.8"
                           ++ CRLF ++ "Host: www.google.com"
                           ++ CRLF ++ "User-agent: Coq"
                           ++ CRLF ++ CRLF ++ "message")
     = inr (Request
              (RequestLine Method__GET
                    (RequestTarget__Origin "pub/WWW/TheProject.html" None)
                    (Version 1 8))
              [Field "Host" "www.google.com";
              Field "User-agent" "Coq"]
              None,
            "message").
Proof. reflexivity. Qed.

Goal parse parseRequest ("HEAD http://www.example.org/ HTTP/1.7"
                              ++ CRLF ++ "Content-Length: 2"
                              ++ CRLF ++ CRLF ++ "message")
     = inr (Request
              (RequestLine Method__HEAD
                  (RequestTarget__Absolute $ URI Scheme__HTTP
                                         (Authority None "www.example.org" None)
                                         "" None)
                  (Version 1 7))
              [Field "Content-Length" "2"]
              (Some "me"), "ssage").
Proof. reflexivity. Qed.

Goal parse parseResponse ("HTTP/1.1 404 Not Found"
                            ++ CRLF ++ CRLF)
     = inr (Response (Status (Version 1 1) 404 (Some "Not Found")) [] None, "").
Proof. reflexivity. Qed.

Definition parse_print_response
  : http_response id -> option string + http_response id * string :=
  parse parseResponse ∘ response_to_string.

Definition parse_print_response_spec (r : http_response id) : Prop :=
  parse_print_response r = inr (r, "").

Example response1 : http_response id :=
  Response (Status (Version 1 1) 200 (Some "OK"))
           [Field "ETag" "tag-foo";
           Field "Content-Length" "11"] (Some "content-bar").

Goal parse_print_response_spec response1.
Proof. reflexivity. Qed.

(** RFC 9110 Section 8.6 / RFC 9112 Section 6.3: conflicting or invalid Content-Length rejected *)
Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "Content-Length: 0"
                            ++ CRLF ++ "Content-Length: 44"
                            ++ CRLF ++ CRLF ++ "body")
     = inl (Some "Conflicting Content-Length.").
Proof. reflexivity. Qed.

Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "Content-Length: 0"
                            ++ CRLF ++ "content-length: invalid"
                            ++ CRLF ++ CRLF)
     = inl (Some "Content-Length not a number.").
Proof. reflexivity. Qed.

Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "Content-Length: 0, 44"
                            ++ CRLF ++ CRLF ++ "body")
     = inl (Some "Conflicting Content-Length.").
Proof. reflexivity. Qed.

(** RFC 9110 Section 8.6 / RFC 9112 Section 6.3 Rule 5: identical duplicate/list Content-Length normalized to a single decimal field *)
Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "ETag: tag-foo"
                            ++ CRLF ++ "Content-Length: 5"
                            ++ CRLF ++ "Content-Length: 5"
                            ++ CRLF ++ CRLF ++ "hello world")
     = inr (Response (Status (Version 1 1) 200 (Some "OK"))
                     [Field "ETag" "tag-foo";
                     Field "Content-Length" "5"]
                     (Some "hello"), " world").
Proof. reflexivity. Qed.

Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "Content-Length: 5, 5"
                            ++ CRLF ++ CRLF ++ "hello world")
     = inr (Response (Status (Version 1 1) 200 (Some "OK"))
                     [Field "Content-Length" "5"]
                     (Some "hello"), " world").
Proof. reflexivity. Qed.

Goal parse parseRequest ("POST /submit HTTP/1.1"
                           ++ CRLF ++ "Host: www.example.org"
                           ++ CRLF ++ "content-length: 05, 5"
                           ++ CRLF ++ CRLF ++ "hello")
     = inr (Request
              (RequestLine Method__POST
                 (RequestTarget__Origin "submit" None)
                 (Version 1 1))
              [Field "Host" "www.example.org";
              Field "Content-Length" "5"]
              (Some "hello"), "").
Proof. reflexivity. Qed.

(** RFC 9112 Section 6.3 Rule 1 / RFC 9110 Sections 7.6.1 & 8.6:
    1xx, 204, and 304 responses terminate at the first empty line and drop framing headers *)
Goal parse parseResponse ("HTTP/1.1 304 Not Modified"
                            ++ CRLF ++ "ETag: tag-foo"
                            ++ CRLF ++ "Content-Length: 5, 5"
                            ++ CRLF ++ CRLF)
     = inr (Response (Status (Version 1 1) 304 (Some "Not Modified"))
                     [Field "ETag" "tag-foo"]
                     None, "").
Proof. reflexivity. Qed.

Goal parse parseResponse ("HTTP/1.1 100 Continue"
                            ++ CRLF ++ "Transfer-Encoding: chunked"
                            ++ CRLF ++ "Content-Length: 5"
                            ++ CRLF ++ CRLF ++ "trailing")
     = inr (Response (Status (Version 1 1) 100 (Some "Continue"))
                     []
                     None, "trailing").
Proof. reflexivity. Qed.

Goal parse parseResponse ("HTTP/1.1 204 No Content"
                            ++ CRLF ++ "Transfer-Encoding: chunked"
                            ++ CRLF ++ "Content-Length: 5"
                            ++ CRLF ++ CRLF ++ "trailing")
     = inr (Response (Status (Version 1 1) 204 (Some "No Content"))
                     []
                     None, "trailing").
Proof. reflexivity. Qed.

Goal parse parseResponse ("HTTP/1.1 304 Not Modified"
                            ++ CRLF ++ "ETag: tag-foo"
                            ++ CRLF ++ "Transfer-Encoding: chunked"
                            ++ CRLF ++ "Content-Length: 5"
                            ++ CRLF ++ CRLF ++ "trailing")
     = inr (Response (Status (Version 1 1) 304 (Some "Not Modified"))
                     [Field "ETag" "tag-foo"]
                     None, "trailing").
Proof. reflexivity. Qed.

(** RFC 9112 Sections 6.1 / 6.2 / 6.3 Rule 3: Transfer-Encoding with Content-Length rejected *)
Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "Transfer-Encoding: chunked"
                            ++ CRLF ++ "Content-Length: 5"
                            ++ CRLF ++ CRLF
                            ++ "5" ++ CRLF ++ "hello" ++ CRLF
                            ++ "0" ++ CRLF ++ CRLF)
     = inl (Some "Transfer-Encoding and Content-Length cannot both be present.").
Proof. reflexivity. Qed.

Goal parse parseRequest ("POST /submit HTTP/1.1"
                           ++ CRLF ++ "Host: www.example.org"
                           ++ CRLF ++ "Content-Length: 5"
                           ++ CRLF ++ "Transfer-Encoding: chunked"
                           ++ CRLF ++ CRLF
                           ++ "5" ++ CRLF ++ "hello" ++ CRLF
                           ++ "0" ++ CRLF ++ CRLF)
     = inl (Some "Transfer-Encoding and Content-Length cannot both be present.").
Proof. reflexivity. Qed.

(** Valid chunked Transfer-Encoding accepted; duplicate Transfer-Encoding rejected *)
Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "Transfer-Encoding: chunked"
                            ++ CRLF ++ CRLF
                            ++ "5" ++ CRLF ++ "hello" ++ CRLF
                            ++ "0" ++ CRLF ++ CRLF)
     = inr (Response (Status (Version 1 1) 200 (Some "OK"))
                     [Field "Transfer-Encoding" "chunked"]
                     (Some "hello"), "").
Proof. reflexivity. Qed.

Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "Transfer-Encoding: chunked"
                            ++ CRLF ++ "Transfer-Encoding: identity"
                            ++ CRLF ++ CRLF
                            ++ "5" ++ CRLF ++ "hello" ++ CRLF
                            ++ "0" ++ CRLF ++ CRLF)
     = inl (Some "Multiple Transfer-Encoding fields are not supported.").
Proof. reflexivity. Qed.

Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "Transfer-Encoding: chunked"
                            ++ CRLF ++ "Transfer-Encoding: chunked"
                            ++ CRLF ++ CRLF
                            ++ "5" ++ CRLF ++ "hello" ++ CRLF
                            ++ "0" ++ CRLF ++ CRLF)
     = inl (Some "Multiple Transfer-Encoding fields are not supported.").
Proof. reflexivity. Qed.

(** Large Content-Length and chunk size return incomplete (None) without unary nat blowup *)
Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "Content-Length: 999999999999"
                            ++ CRLF ++ CRLF ++ "short")
     = inl None.
Proof. reflexivity. Qed.

Goal parse parseResponse ("HTTP/1.1 200 OK"
                            ++ CRLF ++ "Transfer-Encoding: chunked"
                            ++ CRLF ++ CRLF
                            ++ "ffffffffffff" ++ CRLF ++ "short")
     = inl None.
Proof. reflexivity. Qed.

Example line1 : request_line :=
  RequestLine Method__GET (RequestTarget__Origin "index.html" None) (Version 1 1).

Import
  JpathNotations.
Open Scope nat_scope.
Open Scope json_scope.
Open Scope jexp_scope.

Example xreq1 : jexp :=
  xencode line1 +
  jkv "fields"
      (host_localhost +
       jkv "If-Match" (Jexp__Ref 30 ((this @ "fields") @ "ETag") id)).

(* Compute xreq1. *)

Definition jreq1 : IR := jexp_to_IR_weak [] xreq1.
(* Compute jreq1. *)

(* Compute decode jreq1 : string + http_request id. *)

Coercion JSON__String : string >-> json.
Coercion JSON__Number : Z >-> json.
Coercion Jexp__Const : json >-> jexp.

Notation const := Jexp__Const.
Notation ref   := Jexp__Ref.
Notation object := Jexp__Object.

Example xreq2' : jexp :=
  jobj "method" "takeOrder" +
  jobj "user" 2 +
  jkv "order" (Jexp__Ref 30 (((this @ "orders") # 2) @ "ID") id).

Compute xreq2'.

(* From App Require Import *)
(*      Encode. *)
(* From JSON Require Import *)
(*      Printer. *)

(* Example jres1 : IR := encode response1. *)
(* Compute jres1. *)

(* Example response2 : swap_response id := *)
(*   Response__ListOrders [(233, (12, 100, 34, 500)); *)
(*                      (996, (56, 400, 78, 20))]. *)

(* Compute to_string (encode response2). *)
