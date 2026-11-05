require import AllCore.

module type Oracle = {
proc oracle(_: int) : int
}.

module type Adv(O : Oracle) = {
proc run(_: int) : int
}.

module O0 = {
proc oracle(x: int) : int = {
var y;
y <- x+1;
return y;
}
}.

module Oracle(A : Adv, OO : Oracle) = {
proc oracle(x: int) : int = {
var y;
y <@ A(OO).run(x);
return y;
}
}.

module Foo(A : Adv) = {
proc main() : int = {
var r;
r <@ A(Oracle(A,Oracle(A,O0))).run(0);
return r;
}}.

section.

declare module A <: Adv.

axiom A_lossless ( O <:Oracle) :  islossless O.oracle => islossless A(O).run .

lemma x : islossless Foo(A).main. 
islossless. apply (A_lossless (Oracle(A, Oracle(A, O0))) ). 
islossless. apply (A_lossless (Oracle(A, O0)) ). 
islossless. apply (A_lossless (O0)). islossless.

qed.

section.

module M = {
proc run () = {}}.

lemma y : islossless M.run .
islossless.
qed.

op a : int.


end section.
op b = a.

print y.
