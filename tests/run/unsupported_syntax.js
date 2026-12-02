// expect: throw: SyntaxError
// `accessor` fields (the decorators proposal) are not ECMAScript: the source
// is rejected as a SyntaxError by Engine.Parse.
class A { accessor x }
