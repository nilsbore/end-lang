; For Helix, which computes the indentation of a new line from the tree before it, starting at the end of the line above.
; A node that starts there counts as starting on the new line. So the indent comes from what a block belongs to, as in
; the queries of Helix for Python, and only from those that have one, so that `if a: x` adds nothing.

(function_definition body: (block)) @indent @extend
(test_definition body: (block)) @indent @extend
(closure body: (block)) @indent @extend
(const body: (block)) @indent @extend
(let_statement value: (block)) @indent @extend
(assignment value: (block)) @indent @extend
(return_statement (block)) @indent @extend
(break_statement (block)) @indent @extend
(yield_statement (block)) @indent @extend

(if body: (block)) @indent @extend
(if (elif body: (block))) @indent @extend
(if (else body: (block))) @indent @extend
(while body: (block)) @indent @extend
(while (else body: (block))) @indent @extend
(for body: (block)) @indent @extend
(for (else body: (block))) @indent @extend
(let_statement else: (block)) @indent @extend

; Arms can be indented, or level with the `match`.
(match (arms)) @indent @extend
(match (arm)) @extend
(arm body: (block)) @indent @extend

(type_definition (indented)) @indent @extend
(trait_definition (indented)) @indent @extend
(constant_definition (indented)) @indent @extend

[
  (parameters)
  (arguments)
  (closure_parameters)
  (list)
  (record)
  (tuple)
  (parenthesized)
  (index)
  (record_type)
  (tuple_type)
  (type_arguments)
  (trait_members)
  (tuple_pattern)
  (field_pattern)
] @indent

; After these, the block goes on one step further out.
[
  (return_statement)
  (break_statement)
  (continue_statement)
] @extend.prevent-once

[
  ")"
  "]"
  "}"
] @outdent

(elif "elif" @outdent)
(else "else" @outdent)

; A body that is not there yet, such as after `def type Option for T: type =`.
(ERROR
  "=" @indent @extend
  .)

(ERROR
  ":" @indent @extend
  .)

(ERROR
  "=>" @indent @extend
  .)


; An open bracket at the end of a line, while its other half is not there yet
[
  (record (MISSING "}"))
  (list (MISSING "]"))
  (arguments (MISSING ")"))
  (parameters (MISSING ")"))
  (tuple (MISSING ")"))
  (record_type (MISSING "}"))
  (trait_members (MISSING "}"))
] @indent @extend
