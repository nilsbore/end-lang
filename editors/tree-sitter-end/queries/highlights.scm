; Later patterns win, as in Helix and Neovim. So the general ones come first.

; Names

(identifier) @variable

((identifier) @variable.builtin
  (#eq? @variable.builtin "self"))

((identifier) @constructor
  (#match? @constructor "^[A-Z]"))

; `Random.new()` and `Map.new()`: a type in front of a dot
(member
  value: (identifier) @type
  (#match? @type "^[A-Z]"))

(type_identifier) @type

((type_identifier) @type.builtin
  (#match? @type.builtin "^([iu](8|16|32|64)|f(32|64)|String|Vec|Map|Set|Array|Option|Result)$"))

(primitive_type) @type.builtin

(scoped_type (identifier) @type)

(constructor) @constructor

(size) @constant.numeric.integer

(type_parameter name: (type_identifier) @type.parameter)

(field_identifier) @variable.other.member

(shorthand_field_identifier) @variable.other.member

(member name: (identifier) @variable.other.member)

(module_path (identifier) @namespace)

(scoped_identifier (identifier) @namespace)

; Functions

(function_definition name: (function_name (identifier) @function))

(trait_member name: (identifier) @function)

(call function: (identifier) @function)

(call function: (member name: (identifier) @function.method))

(call function: (scoped_identifier (identifier) @function .))

; `Some(x)` and `Person(name = "Ann")`
((call function: (identifier) @constructor)
  (#match? @constructor "^[A-Z]"))

; `i32(x)` converts
((call function: (identifier) @type.builtin)
  (#match? @type.builtin "^([iu](8|16|32|64)|f(32|64))$"))

(call function: (primitive_type) @type.builtin)

(parameter name: (identifier) @variable.parameter)

(closure_parameters (closure_parameter pattern: (identifier) @variable.parameter))

(closure parameters: (identifier) @variable.parameter)

; Literals

(integer) @constant.numeric.integer

(float) @constant.numeric.float

(boolean) @constant.builtin.boolean

(character) @constant.character

(string) @string

(text_with_values) @string

(interpolation) @none

(format) @constant.numeric

(interpolation "{" @punctuation.special "}" @punctuation.special)

(escape_sequence) @constant.character.escape

(wildcard) @variable.builtin

(comment) @comment

; Keywords

[
  "def"
  "fn"
  "const"
] @keyword.function

(test) @keyword.function

[
  "type"
  "trait"
] @keyword.storage.type

"let" @keyword.storage

[
  "given"
  "dyn"
  "ref"
  "mut"
  (private)
  (lazy)
  (fields)
  (without_copy)
] @keyword.storage.modifier

(permission) @keyword.storage.modifier

[
  "export"
  "from"
  "import"
] @keyword.control.import

[
  "open"
  "close"
] @keyword

[
  "if"
  "elif"
  "else"
  "match"
] @keyword.control.conditional

[
  "while"
  "for"
  "in"
  "break"
  "continue"
] @keyword.control.repeat

[
  "return"
  "yield"
] @keyword.control.return

[
  "and"
  "or"
  "not"
] @keyword.operator

; `for T: type` in a signature
(type_parameters "for" @keyword)

; Operators and punctuation

[
  "+"
  "-"
  "*"
  "/"
  "%"
  "=="
  "!="
  "<"
  "<="
  ">"
  ">="
  "&"
  "|"
  "?"
  "="
  "+="
  "-="
  "*="
  "/="
  "%="
  "**"
] @operator

[
  "->"
  "=>"
] @punctuation.special

[
  ","
  "."
  ":"
  "::"
] @punctuation.delimiter

[
  "("
  ")"
  "["
  "]"
  "{"
  "}"
] @punctuation.bracket
