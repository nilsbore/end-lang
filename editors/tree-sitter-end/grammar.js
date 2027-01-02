/**
 * @file The grammar of End, for editors. `src/parser.rs` is the one that counts, and this one follows it. It
 * accepts more than the compiler, because it only has to find out what each word is.
 */

/// <reference types="tree-sitter-cli/dsl" />
// @ts-check

const PREC = {
  closure: -1,
  or: 1,
  and: 2,
  // `not a == b` is `not (a == b)`, and `not a and b` is `(not a) and b`, as in `src/parser.rs`.
  not: 3,
  // `let Some(x) = a and b` is a pattern and a condition.
  let_condition: 4,
  compare: 5,
  add: 6,
  multiply: 7,
  unary: 8,
  postfix: 9,
};

const sep1 = (rule, separator) => seq(rule, repeat(seq(separator, rule)));
const commas = (rule) => optional(seq(sep1(rule, ','), optional(',')));

// Parts of a text, and `{{` in one with values
const content = ($, characters) => alias(token.immediate(prec(1, characters)), $.string_content);
const brace = ($) => alias(token.immediate(prec(2, choice('{{', '}}'))), $.escape_sequence);

module.exports = grammar({
  name: 'end',

  externals: $ => [$._newline, $._indent, $._dedent, $._error_sentinel],

  extras: $ => [/\s/, $.comment],

  word: $ => $.identifier,

  supertypes: $ => [$._definition, $._statement, $._expression, $._type, $._pattern],

  conflicts: $ => [
    // Only what comes after the next type tells if it was a default.
    [$._plain_parameter, $._parameter_with_default],
    // After a comma comes another type parameter, or the next member.
    [$._member_type_parameters],
  ],

  rules: {
    source_file: $ => seq(
      optional($._newline),
      optional(seq(sep1($._definition, $._newline), optional($._newline))),
    ),

    comment: _ => token(seq('#', /.*/)),

    // Definitions

    _definition: $ => choice(
      $.import,
      $.type_definition,
      $.trait_definition,
      $.function_definition,
      $.test_definition,
      $.constant_definition,
      $.implementation,
      $.open,
      $.close,
    ),

    import: $ => choice(
      seq(optional('export'), 'from', field('module', $.module_path), 'import', sep1($.imported, ',')),
      seq(optional('export'), 'import', field('module', $.module_path)),
    ),

    module_path: $ => sep1($.identifier, '.'),

    imported: $ => seq($.identifier, optional(seq('&', alias($.identifier, $.type_identifier)))),

    type_definition: $ => seq(
      optional('export'),
      'def',
      'type',
      field('name', alias($.identifier, $.type_identifier)),
      optional(alias($._type_definition_parameters, $.type_parameters)),
      optional($.without_copy),
      '=',
      choice(
        $._type_body,
        alias($._indented_type, $.indented),
      ),
    ),

    // A body on the lines after `=`. Only `indents.scm` needs a node for it.
    _indented_type: $ => seq($._indent, $._type_body, optional($._newline), $._dedent),

    _indented_members: $ => seq($._indent, $.trait_members, optional($._newline), $._dedent),

    _indented_value: $ => seq($._indent, $._expression, optional($._newline), $._dedent),

    _type_body: $ => choice($._type, $.variants),

    without_copy: _ => seq('without', 'copy'),

    variants: $ => repeat1(seq('|', $.variant)),

    variant: $ => seq(
      field('name', alias($.identifier, $.constructor)),
      optional(seq('(', commas($._type), ')')),
    ),

    trait_definition: $ => seq(
      optional('export'),
      'def',
      'trait',
      field('name', alias($.identifier, $.type_identifier)),
      alias($._trait_definition_parameters, $.type_parameters),
      '=',
      choice(
        $.trait_members,
        alias($._indented_members, $.indented),
      ),
    ),

    trait_members: $ => seq('{', commas($.trait_member), '}'),

    trait_member: $ => seq(field('name', $.identifier), ':', field('type', $._type), optional(alias($._member_type_parameters, $.type_parameters))),

    function_definition: $ => seq(
      optional('export'),
      'def',
      optional(seq(field('owner', $._owner), '.')),
      field('name', $.function_name),
      $.parameters,
      '->',
      field('result', $._type),
      optional($.type_parameters),
      '=',
      field('body', $._function_body),
    ),

    // `def (Show & Box).show(...)`
    _owner: $ => choice($._simple_type, prec(3, seq('(', $.intersection_type, ')'))),

    function_name: $ => $._member_name,

    // `def test "an empty text has no words" = ...`
    test_definition: $ => seq(
      'def',
      alias($.identifier, $.test),
      field('name', $.string),
      optional(seq('->', field('result', $._type))),
      '=',
      field('body', $._function_body),
    ),

    constant_definition: $ => seq(
      optional('export'),
      'def',
      optional(alias('lazy', $.lazy)),
      field('name', $.identifier),
      ':',
      field('type', $._type),
      optional($.type_parameters),
      '=',
      field('value', choice($._expression, alias($._indented_value, $.indented))),
    ),

    // `def Equal & Pair[T, U] for T: Equal, U: Equal`
    implementation: $ => seq('def', field('type', $.intersection_type), optional($.type_parameters)),

    open: $ => seq(optional('export'), 'open', field('type', choice($._simple_type, $.intersection_type)), optional($.type_parameters)),

    close: $ => seq('close', field('type', choice($._simple_type, $.intersection_type))),

    parameters: $ => seq('(', commas($.parameter), ')'),

    // `*values: T` and `**values: T` are for any number of arguments.
    parameter: $ => seq(
      optional(choice('*', '**', alias('lazy', $.lazy))),
      field('name', choice($.identifier, alias('lazy', $.identifier))),
      ':',
      field('type', $._type),
      optional(seq('=', field('default', $._expression))),
    ),

    type_parameters: $ => seq('for', sep1($.type_parameter, ',')),

    // Of a member of a trait. All but the first start with a capital letter, which no other member does.
    _member_type_parameters: $ => seq('for', $.type_parameter, repeat(seq(',', alias($._capital_parameter, $.type_parameter)))),

    _capital_parameter: $ => prec.dynamic(1, seq(field('name', alias($._capital_name, $.type_identifier)), ':', field('bound', $._bound))),

    _capital_name: _ => token(prec(1, /\p{Lu}[\p{L}\p{N}_]*/u)),

    type_parameter: $ => prec.right(seq(
      field('name', alias($.identifier, $.type_identifier)),
      ':',
      field('bound', $._bound),
      optional($.without_copy),
    )),

    // Those of a type can have a default, as in `for T: type, U: type = T`. The one that implements a trait cannot.
    _type_definition_parameters: $ => seq('for', sep1($._definition_parameter, ',')),

    _trait_definition_parameters: $ => seq('for', $.type_parameter, repeat(seq(',', $._definition_parameter))),

    _definition_parameter: $ => choice(alias($._plain_parameter, $.type_parameter), alias($._parameter_with_default, $.type_parameter)),

    _plain_parameter: $ => seq(field('name', alias($.identifier, $.type_identifier)), ':', field('bound', $._bound)),

    _parameter_with_default: $ => seq(
      field('name', alias($.identifier, $.type_identifier)),
      ':',
      field('bound', $._bound),
      '=',
      field('default', $._type),
    ),

    _bound: $ => choice($._type, $.fields_bound, alias($.bounds, $.intersection_type)),

    bounds: $ => prec.left(2, seq($.fields_bound, repeat1(seq('&', $._bound_part)))),

    _bound_part: $ => choice($._simple_type, $.fields_bound),

    // `fields ToString`, `variants ToString` or `tuple ToString`, which are only special words in front of something else
    fields_bound: $ => seq(alias($.identifier, $.fields), $._simple_type),

    _function_body: $ => choice($._value_body, $.assignment, $.yield_statement),

    // Statements

    // Only empty while it is being written. See `must_start_block` in `src/scanner.c`.
    block: $ => seq(
      $._indent,
      optional(seq(sep1($._statement, $._newline), optional($._newline))),
      $._dedent,
    ),

    _statement: $ => choice(
      $.let_statement,
      $.return_statement,
      $.break_statement,
      $.continue_statement,
      $.yield_statement,
      $.assignment,
      $.expression_statement,
      $._control,
    ),

    // `const let` is a variable of the compiler.
    let_statement: $ => prec.right(seq(
      optional('const'),
      'let',
      field('pattern', $._pattern),
      optional(seq(':', field('type', $._type))),
      '=',
      field('value', $._value_body),
      optional(seq('else', ':', field('else', $._control_body))),
    )),

    return_statement: $ => prec.right(seq('return', optional($._value_body))),

    break_statement: $ => prec.right(seq('break', optional($._value_body))),

    continue_statement: _ => 'continue',

    // The next value of a generator
    yield_statement: $ => prec.right(seq('yield', $._value_body)),

    assignment: $ => prec.right(1, seq(field('target', $._expression), choice('=', '+=', '-=', '*=', '/=', '%='), field('value', $._value_body))),

    expression_statement: $ => $._expression,

    // What can be given to a variable, or be the body of a function.
    _value_body: $ => choice($._expression, $._control, $.block),

    // After `:` or `=>`: one statement on the same line, or a block.
    _control_body: $ => choice($._statement, $.block),

    _control: $ => choice($.if, $.match, $.while, $.for),

    if: $ => prec.right(seq(
      'if',
      field('condition', $.conditions),
      ':',
      field('body', $._control_body),
      repeat($.elif),
      optional($.else),
    )),

    elif: $ => prec.right(seq('elif', field('condition', $.conditions), ':', field('body', $._control_body))),

    else: $ => prec.right(seq('else', ':', field('body', $._control_body))),

    conditions: $ => sep1(choice(prec(PREC.let_condition, $._expression), $.let_condition), 'and'),

    let_condition: $ => prec(PREC.let_condition, seq('let', field('pattern', choice($._pattern, $.or_pattern)), '=', field('value', $._expression))),

    match: $ => prec.right(seq(
      'match',
      field('value', $._expression),
      ':',
      choice(
        repeat1($.arm),
        $.arms,
      ),
    )),

    // Arms that are indented more than the `match`
    arms: $ => seq($._indent, optional(seq(repeat1(choice($.arm, seq(optional($._newline), $.repeated_arm))), optional($._newline))), $._dedent),

    // `const for variant in T.variants: | variant(*values) => ...`
    repeated_arm: $ => prec.right(seq(
      'const',
      'for',
      field('variable', $.identifier),
      'in',
      field('variants', $._expression),
      ':',
      choice($.arm, seq($._indent, $.arm, optional($._newline), $._dedent)),
    )),

    arm: $ => prec.right(seq(
      '|',
      field('pattern', choice($._pattern, $.or_pattern)),
      optional(seq('if', field('condition', $.conditions))),
      '=>',
      field('body', $._control_body),
    )),

    while: $ => prec.right(seq(
      'while',
      field('condition', $.conditions),
      ':',
      field('body', $._control_body),
      optional($.else),
    )),

    // `const for` is one that the compiler writes out.
    for: $ => prec.right(seq(
      optional('const'),
      'for',
      field('pattern', $._pattern),
      optional($._type_name),
      'in',
      field('items', $._expression),
      ':',
      field('body', $._control_body),
      optional($.else),
    )),

    // Expressions

    _expression: $ => choice(
      $.identifier,
      $.scoped_identifier,
      $.integer,
      $.float,
      $.string,
      $.text_with_values,
      $.character,
      $.boolean,
      $.list,
      $.record,
      $.tuple,
      $.parenthesized,
      $.unit,
      $.closure,
      $.const,
      $.call,
      $.index,
      $.member,
      $.access,
      $.try,
      $.unary_expression,
      $.not_expression,
      $.binary_expression,
      alias($._primitive_type, $.primitive_type),
    ),

    // Inside brackets, `if` and `match` are values too.
    _value: $ => choice($._expression, $.if, $.match),

    scoped_identifier: $ => seq($.identifier, repeat1(seq('::', $.identifier))),

    // `*pair` and `const for ...` stand for several values.
    _element: $ => choice($._value, $.unpack, $.each_argument),

    list: $ => seq('[', commas($._element), ']'),

    record: $ => seq('{', commas($.field_value), '}'),

    field_value: $ => choice(
      seq(field('name', alias($.identifier, $.field_identifier)), '=', field('value', $._value)),
      $.spread,
      $.each_argument,
      $._expression,
    ),

    spread: $ => seq('**', $._expression),

    // `*pair`, in calls, tuples and lists
    unpack: $ => seq('*', $._expression),

    unit: _ => seq('(', ')'),

    parenthesized: $ => seq('(', $._value, ')'),

    tuple: $ => seq('(', choice(seq($._element, ',', commas($._element)), $.unpack, $.each_argument), ')'),

    closure: $ => prec.right(PREC.closure, seq(
      'fn',
      field('parameters', choice($.closure_parameters, $.identifier, $.field_pattern)),
      optional(seq('->', field('result', $._type))),
      '=>',
      field('body', $._function_body),
    )),

    // `const f(x)`, or `const:` and a block
    const: $ => prec.right(PREC.closure, seq('const', choice($._value, seq(':', field('body', $._control_body))))),

    closure_parameters: $ => seq('(', commas($.closure_parameter), ')'),

    closure_parameter: $ => seq(field('pattern', $._pattern), optional(seq(':', field('type', $._type)))),

    call: $ => prec(PREC.postfix, seq(field('function', $._expression), $.arguments)),

    arguments: $ => seq('(', commas($.argument), ')'),

    argument: $ => choice(
      seq(field('name', alias($.identifier, $.field_identifier)), '=', field('value', $._value)),
      $.spread,
      $.unpack,
      $.each_argument,
      $._value,
    ),

    // `const for field: F in T.fields: field = value`
    each_argument: $ => prec.right(seq(
      'const',
      'for',
      field('pattern', $._pattern),
      optional($._type_name),
      'in',
      field('items', $._expression),
      ':',
      optional(seq(field('name', alias($.identifier, $.field_identifier)), '=')),
      field('value', $._value),
    )),

    // In a `const for`, a name for the type of the variable
    _type_name: $ => seq(':', field('type', alias($.identifier, $.type_identifier))),

    index: $ => prec(PREC.postfix, seq(field('value', $._expression), '[', choice(commas($._type_argument_or_value), $.range), ']')),

    // `v[a..b]`, `v[a..]`, `v[..b]`
    range: $ => seq(optional(field('start', $._value)), '..', optional(field('end', $._value))),

    // `v[i]` and `Vec[i32]` look the same.
    _type_argument_or_value: $ => $._value,

    member: $ => prec(PREC.postfix, seq(field('value', $._expression), '.', field('name', $._member_name))),

    // Words of definitions can be names after a dot, as in `File.open(path)`.
    _member_name: $ => choice(
      $.identifier,
      alias(choice('open', 'close', 'from', 'import', 'break', 'continue', 'and', 'or', 'not'), $.identifier),
    ),

    access: $ => prec(PREC.postfix, seq(field('value', $._expression), '.', field('permission', $.permission))),

    permission: _ => choice('give', 'share', 'ref', 'mut', 'dyn'),

    try: $ => prec(PREC.postfix, seq($._expression, '?')),

    unary_expression: $ => prec(PREC.unary, seq(field('operator', '-'), field('operand', $._expression))),

    not_expression: $ => prec(PREC.not, seq('not', field('operand', $._expression))),

    binary_expression: $ => {
      const table = [
        [PREC.or, 'or', prec.left],
        [PREC.and, 'and', prec.left],
        [PREC.compare, choice('==', '!=', '<', '<=', '>', '>='), prec.left],
        [PREC.add, choice('+', '-'), prec.left],
        [PREC.multiply, choice('*', '/', '%'), prec.left],
      ];
      return choice(...table.map(([precedence, operator, associate]) =>
        // @ts-ignore
        associate(precedence, seq(field('left', $._expression), field('operator', operator), field('right', $._expression)))));
    },

    // Types

    _type: $ => choice(
      $._simple_type,
      $.intersection_type,
      $.union_type,
      $.permission_type,
      $.function_type,
    ),

    _simple_type: $ => choice(
      alias($.identifier, $.type_identifier),
      alias($._primitive_type, $.primitive_type),
      alias('type', $.primitive_type),
      $.generic_type,
      $.scoped_type,
      $.tuple_type,
      $.unit_type,
      $.record_type,
      alias($.integer, $.size),
      $.dyn_type,
    ),

    // `dyn Show`, or `dyn (A) -> B` for any function like that
    dyn_type: $ => choice(seq('dyn', field('trait', $._simple_type)), prec(1, seq('dyn', field('trait', $.function_type)))),

    _primitive_type: _ => choice('bool', 'int', 'nat', 'real', 'char', 'str'),

    generic_type: $ => seq(
      field('name', choice(alias($.identifier, $.type_identifier), $.scoped_type)),
      $.type_arguments,
    ),

    scoped_type: $ => seq($.identifier, repeat1(seq('::', $.identifier))),

    type_arguments: $ => seq('[', commas($._type_argument), ']'),

    // A type, or a size such as `N * M + 1`.
    _type_argument: $ => choice($._type, $.size_expression),

    size_expression: $ => choice(
      prec.left(PREC.add, seq($._type_argument, choice('+', '-'), $._type_argument)),
      prec.left(PREC.multiply, seq($._type_argument, '*', $._type_argument)),
    ),

    unit_type: _ => seq('(', ')'),

    // Also the parameters of a function type, which can have names: `(c: C, place: P) -> T`
    tuple_type: $ => seq('(', sep1(choice($._type_argument, $.parameter), ','), optional(','), ')'),

    record_type: $ => seq('{', commas($.field_declaration), '}'),

    field_declaration: $ => seq(
      optional(alias('private', $.private)),
      optional(alias('lazy', $.lazy)),
      field('name', alias(choice($.identifier, 'private', 'lazy'), $.field_identifier)),
      ':',
      field('type', $._type),
      optional(seq('=', field('default', $._expression))),
    ),

    intersection_type: $ => prec.left(2, seq($._simple_type, repeat1(seq('&', $._bound_part)))),

    union_type: $ => prec.left(1, seq(
      choice($._simple_type, $.intersection_type),
      repeat1(seq('|', choice($._simple_type, $.intersection_type))),
    )),

    permission_type: $ => prec.right(seq(
      choice('given', 'ref', 'mut'),
      optional(seq('[', commas($.place), ']')),
      $._type,
    )),

    place: $ => sep1($.identifier, '.'),

    function_type: $ => prec.right(1, seq(
      choice($._simple_type, $.intersection_type, $.union_type),
      '->',
      $._type,
    )),

    // Patterns

    _pattern: $ => choice(
      $.identifier,
      $.wildcard,
      $.integer,
      $.float,
      $.negative,
      $.string,
      $.character,
      $.boolean,
      $.tuple_pattern,
      $.field_pattern,
      $.variant_pattern,
    ),

    // `1 | 2`
    or_pattern: $ => prec.left(seq($._pattern, repeat1(seq('|', $._pattern)))),

    wildcard: _ => '_',

    negative: $ => seq('-', choice($.integer, $.float)),

    tuple_pattern: $ => seq('(', commas(choice($._pattern, $.or_pattern)), ')'),

    field_pattern: $ => seq('{', commas($.field_pattern_item), '}'),

    field_pattern_item: $ => choice(
      seq(field('name', alias($.identifier, $.field_identifier)), '=', field('pattern', choice($._pattern, $.or_pattern))),
      field('name', alias($.identifier, $.shorthand_field_identifier)),
    ),

    // `Some(x)`, `i32(n)` and `char(c)`
    variant_pattern: $ => seq(
      field('name', choice(alias($.identifier, $.constructor), alias($._primitive_type, $.primitive_type))),
      '(',
      choice(commas(choice($._pattern, $.or_pattern)), $.rest_pattern),
      ')',
    ),

    // `variant(*values)`
    rest_pattern: $ => seq('*', choice($.identifier, $.wildcard)),

    // Literals

    identifier: _ => /[\p{L}_][\p{L}\p{N}_]*/u,

    integer: _ => /\d[\d_]*|0x[0-9a-fA-F_]+|0b[01_]+|0o[0-7_]+/,

    float: _ => token(choice(
      /\d[\d_]*\.\d[\d_]*([eE][+-]?\d[\d_]*)?/,
      /\d[\d_]*[eE][+-]?\d[\d_]*/,
    )),

    boolean: _ => choice('true', 'false'),

    // `r` is for texts without escapes, and `"""` for several lines.
    string: $ => choice(
      seq('"', repeat(choice(content($, /[^"\\\n]+/), $.escape_sequence)), token.immediate('"')),
      seq('r"', repeat(content($, /[^"\n]+/)), token.immediate('"')),
      seq('"""', repeat(choice(content($, /[^"\\]+|"/), $.escape_sequence)), token.immediate(prec(2, '"""'))),
      seq('r"""', repeat(content($, /[^"]+|"/)), token.immediate(prec(2, '"""'))),
    ),

    // `f"{count} files"`
    text_with_values: $ => choice(
      seq('f"', repeat(choice(content($, /[^"\\\n{}]+/), $.escape_sequence, brace($), $.interpolation)), token.immediate('"')),
      seq('rf"', repeat(choice(content($, /[^"\n{}]+/), brace($), $.interpolation)), token.immediate('"')),
      seq('f"""', repeat(choice(content($, /[^"\\{}]+|"/), $.escape_sequence, brace($), $.interpolation)), token.immediate(prec(2, '"""'))),
      seq('rf"""', repeat(choice(content($, /[^"{}]+|"/), brace($), $.interpolation)), token.immediate(prec(2, '"""'))),
    ),

    interpolation: $ => seq(token.immediate(prec(1, '{')), $._expression, optional($.format), '}'),

    // `:<8`, `:>8.2`, `:.2` or `:02`
    format: _ => token(/:[<>]?[0-9]*(\.[0-9]+)?/),

    escape_sequence: _ => token.immediate(choice(
      /\\[ntr0\\"']/,
      /\\x[0-9a-fA-F]{2}/,
      /\\u\{[0-9a-fA-F]+\}/,
    )),

    character: _ => token(seq("'", choice(/[^'\\\n]/, /\\[ntr0\\"']/, /\\x[0-9a-fA-F]{2}/, /\\u\{[0-9a-fA-F]+\}/), "'")),
  },
});
