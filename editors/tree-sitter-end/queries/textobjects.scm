; For Helix: `maf` selects a function, `mif` its body, and so on.

(function_definition
  body: (_) @function.inside) @function.around

(test_definition
  body: (_) @function.inside) @function.around

(closure
  body: (_) @function.inside) @function.around

(type_definition) @class.around

(trait_definition
  (trait_members) @class.inside) @class.around

(parameters
  ((parameter) @parameter.inside . ","? @parameter.around) @parameter.around)

(arguments
  ((argument) @parameter.inside . ","? @parameter.around) @parameter.around)

(comment) @comment.inside

(comment)+ @comment.around

(test_definition) @test.around
