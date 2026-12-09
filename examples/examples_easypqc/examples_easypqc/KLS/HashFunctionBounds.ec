require import AllCore Distr DBool List Dexcepted.
require import FunSamplingLib. 

abstract theory BF.

type X.
type Y.

op xdef : X.


clone import LambdaReprogram as Reprogram with
  type X <- X,
  type Y <- Y.

qmodule type BFOi_t = {
   proc init() : unit
   proc hc(x : X) : bool 
   qproc hq(x : X ) : bool
}.


module BFO0 : BFOi_t  = {
   proc init() = {}
   proc hc( x : X ) : bool = {return false; }
   qproc hq( x : X ) : bool = { return false; }
}.

module BFO1 : BFOi_t  = {
   var h : X -> bool
   proc init() = { h <$ dboolf; }
   proc hc( x : X ) : bool = {return h x; }
   qproc hq( x : X ) : bool = { return h x; }
}.

qmodule type BFO_t = { include BFOi_t [hc,hq] }.

qmodule type BFO_D(BFO : BFO_t) = {
   proc dist() : bool
}.

qmodule type BFO_F(BFO : BFO_t) = {
   proc find() : X
}.

module BFO_Find(A : BFO_F) = {
   proc main() : bool = {
       var x;
       BFO1.init();
       x <@ A(BFO1).find();
       return (BFO1.h x);
   }
}.

module BFO_Dist(BFO : BFOi_t, A : BFO_D) = {
   proc main() : bool = {
       var b;
       BFO.init();
       b <@ A(BFO).dist();
       return b;
   }
}.

axiom bfo_assumption qbfo (H <: BFOi_t) (A <: BFO_D {-BFO1, -BFO0}) &m :  
   0 <= qbfo => qbound A(H).dist [H.hq : qbfo]  =>
   `| Pr [ BFO_Dist(BFO0, A).main() @ &m : res ] -
        Pr [ BFO_Dist(BFO1, A).main() @ &m : res ] | <= 8%r*lambda*(qbfo+1)%r^2.

module (Red_D (A: BFO_F) : BFO_D) (O : BFO_t) = {
  proc dist() = {
    var x, b;
    x <@ A(O).find();
    b <@ O.hc (x);
    return b;
  }
}.
 
section.
declare op qbfoF : int.
declare axiom qF_ge0 : 0 <= qbfoF. 

declare qmodule A <: BFO_F  {-BFO1}.

declare axiom qbound1 (O <: BFO_t) : qbound A(O).find [O.hq : qbfoF].

lemma find_implies_dist (A <: BFO_F {-BFO1}) &m :  
  Pr[ BFO_Find(A).main() @ &m : res] =
  `| Pr [ BFO_Dist(BFO0, Red_D(A)).main() @ &m : res ] -
        Pr [ BFO_Dist(BFO1, Red_D(A)).main() @ &m : res ] |.
proof.
have -> : Pr [ BFO_Dist(BFO0, Red_D(A)).main() @ &m : res ] = 0%r.     
byphoare => //.
hoare.
 proc. by inline*; auto. 
rewrite /= StdOrder.RealOrder.normrN StdOrder.RealOrder.ger0_norm 1:Pr[mu_ge0] //.
byequiv => //.
proc. inline*. wp. call( : ={glob BFO1}). by sim. by sim.
by auto => />.
qed.



lemma find_bound (A <: BFO_F (* [ find : `{N cbfoAF, #BFO.h : qbfoF} ]*) {-BFO1}) &m :  
  Pr[ BFO_Find(A).main() @ &m : res] <= 8%r*lambda*(qbfoF+1)%r^2.
proof.
rewrite (find_implies_dist A). rewrite /bfo.
apply (bfo_assumption (qbfoF) BFO1 (Red_D(A)) _ ). smt(qF_ge0). qbound. smt(qF_ge0). 
qed.
end section.

(* Generalization to multiple lambdas *)

type Aux.
module type GBFO_ti = {
   proc init(ps : X -> real) : unit
   proc hc ( x : X) : bool
   qproc hq( x : X ) : bool 
}.


qmodule type GBFO_F(O : BFO_t) = {
   proc lambdas() : (X -> real) {}
   proc find() : X { O.hq }
}.

clone import MixLambdaDFun with
   type DFBM.X <- X,
   theory DFBM.MUFF <- MUFF.

import DFBM.

module GBFO1  = {
   var h : X -> bool
   proc init(ps : X -> real) = {  h <$ dfun_biased ps; }
   proc hc( x : X ) : bool = { return h x; }
   qproc hq( x : X ) : bool = { return h x; }
}.

module GBFO_Find(A : GBFO_F) = {
   proc main(lambda : real) : bool = {
       var x, ps,r;
       r <- false;
       ps <@ A(GBFO1).lambdas();
       if (forall x, 0%r <= ps x <= lambda) {
         GBFO1.init(ps);
         x <@ A(GBFO1).find();
         r <- (GBFO1.h x);
       }
       return r;
   }
}.

(* Reduction: the GBFO wrapper. The oracle W_g(BFO) answers x with
   BFO.hq x /\ keep1 x, where keep1 is an independent biased function. *)
module W_g (BFO : BFO_t) : BFO_t = {
   var keep1 : X -> bool
   proc hc(x : X) : bool = { var b; b <@ BFO.hc(x); return b /\ keep1 x; }
   qproc hq(x : X) : bool = { var b; b <@ BFO.hq(x); return b /\ keep1 x; }
}.

module (Red_G (A : GBFO_F) : BFO_F) (BFO : BFO_t) = {
   proc find() : X = {
      var ps, x;
      ps <@ A(GBFO1).lambdas();
      if (forall x, 0%r <= ps x <= lambda) {
         W_g.keep1 <$ dfun_biased (fun x => ps x / lambda);
         x <@ A(W_g(BFO)).find();
      } else {
         x <- xdef;
      }
      return x;
   }
}.

(* Intermediate game: the GBFO game with the table sampled from BFO1 and
   the coin W_g.keep1; the output is the same as GBFO_Find. *)
module PM2 = {
   proc init(ps : X -> real) : unit = {
      var g;
      g <$ dboolf;
      W_g.keep1 <$ dfun_biased (fun x => ps x / lambda);
      GBFO1.h <- fun x => g x /\ W_g.keep1 x;
      BFO1.h <- g;
   }
}.

module GBFO_Find2(A : GBFO_F) = {
   proc main(lambda : real) : bool = {
      var x, ps, r;
      r <- false;
      ps <@ A(GBFO1).lambdas();
      if (forall x, 0%r <= ps x <= lambda) {
         PM2.init(ps);
         x <@ A(GBFO1).find();
         r <- GBFO1.h x;
      }
      return r;
   }
}.

module PM = {
   proc run(ps : X -> real) : X -> bool = {
      var g, h;
      g <$ dboolf;
      W_g.keep1 <$ dfun_biased (fun x => ps x / lambda);
      h <- fun x => g x /\ W_g.keep1 x;
      BFO1.h <- g;
      return h;
   }
}.

lemma pm_eq (ps0 : X -> real) :
  0%r < lambda < 1%r =>
  (forall x, 0%r <= ps0 x <= lambda) =>
  equiv [ MixLambda.left ~ PM.run : ps{1} = ps0 /\ ps{2} = ps0 ==> ={res} ].
proof.
move=> lam_01 Hps.
proc; rnd : *0 *0; auto => />.
rewrite distr_equality ?dmap_id //#.
qed.

section.

declare op qbfoF : int.
declare axiom qF_ge0 : 0 <= qbfoF.

declare qmodule A <: GBFO_F {-GBFO1, -BFO1, -W_g}.

declare axiom qbound1 (O <: BFO_t) : qbound A(O).find [O.hq : qbfoF].

lemma red_bound &m :
    Pr [ BFO_Find(Red_G(A)).main() @ &m : res ] <= 
       8%r*lambda*(qbfoF+1)%r^2.
proof.
apply (find_bound qbfoF qF_ge0 (Red_G(A)) _ (Red_G(A)) &m).
move=> O.
have Hq := qbound1 (W_g(O)).
qbound.
smt(qF_ge0).
qed.

(* Remaining step: the GBFO game is bounded by the BFO game of the reduction.
   Plan: swap lambdas before the BFO init, use pm_eq at the init step, and
   match the check branch. *)
lemma init_eq :
  equiv [ GBFO1.init ~ PM2.init :
          ={ps} /\ (forall x, 0%r <= ps{1} x <= lambda) ==>
          ={glob GBFO1} ].
proof.
have lam_01 := Reprogram.lambda_bound.
proc; rnd : *0 *0; auto => />.
move=> *.
rewrite distr_equality ?dmap_id //#.
qed.

lemma gbfo_find2 (Adv <: GBFO_F {-GBFO1, -BFO1, -W_g}) :
  equiv [ GBFO_Find(Adv).main ~ GBFO_Find2(Adv).main :
          ={arg, glob GBFO1, glob Adv} /\ arg{1} = lambda ==> ={res} ].
proof.
proc.
seq 2 2 : (={r, ps, glob GBFO1, glob Adv, lambda} /\ lambda{1} = lambda).
+ call (_: ={glob GBFO1}); auto => />.
if.
+ move=> &1 &2 />; smt().
+ seq 1 1 : (={glob GBFO1, glob Adv} /\ lambda{1} = lambda).
  + call init_eq; auto => />.
  seq 1 1 : (={x, glob GBFO1, glob Adv} /\ lambda{1} = lambda).
  + call (_: ={glob GBFO1}).
    + by sim.
    + auto => />.
  auto => />; smt().
skip => />.
qed.

lemma neg_forall_contra (ps : X -> real) (l : real) :
  (forall x, 0%r <= ps x <= l) => !(forall x, 0%r <= ps x <= l) => false.
proof. by move=> h1 h2; apply h2 => x; apply h1. qed.

lemma gbfo_bfo (Adv <: GBFO_F {-GBFO1, -BFO1, -W_g}) :
  equiv [ GBFO_Find2(Adv).main ~ BFO_Find(Red_G(Adv)).main :
          ={glob GBFO1, glob Adv} /\ arg{1} = lambda ==> res{1} => res{2} ].
proof.
proc. inline*.
swap{2} 1 1.
sp 1 0.
seq 1 1 : (={ps, glob GBFO1, glob Adv} /\ lambda{1} = Reprogram.lambda /\ r{1} = false).
+ call (_: ={glob GBFO1}); auto => />.
if{1}.
+ sp 1 0.
  seq 1 1 : (g{1} = BFO1.h{2} /\ ps0{1} = ps{2} /\ ps{1} = ps{2} /\ (glob Adv){1} = (glob Adv){2} /\ lambda{1} = Reprogram.lambda /\ (forall (x1 : X), 0%r <= ps{1} x1 <= lambda{1})).
  + rnd; skip => />.
  if{2}.
  + seq 1 1 : (W_g.keep1{1} = W_g.keep1{2} /\ g{1} = BFO1.h{2} /\ ps0{1} = ps{2} /\ ps{1} = ps{2} /\ (glob Adv){1} = (glob Adv){2} /\ lambda{1} = Reprogram.lambda).
    + rnd; skip => />; smt().
    sp 2 0.
    seq 1 1 : (x{1} = x0{2} /\ (glob Adv){1} = (glob Adv){2} /\ lambda{1} = Reprogram.lambda /\ GBFO1.h{1} = (fun x1 => BFO1.h{2} x1 /\ W_g.keep1{2} x1)).
    + call (_: GBFO1.h{1} = (fun x1 => BFO1.h{2} x1 /\ W_g.keep1{2} x1)).
      + by proc; inline *; auto => />; smt().
      + auto => />; smt().
    auto => />; smt().
  + exfalso.
    move=> &1 &2 H.
    apply (neg_forall_contra ps{2} Reprogram.lambda).
    + move=> x; smt().
    + smt().
+ seq 0 1 : (r{1} = false /\ ps{1} = ps{2} /\ (glob Adv){1} = (glob Adv){2} /\ lambda{1} = Reprogram.lambda /\ !(forall (x1 : X), 0%r <= ps{1} x1 <= lambda{1})).
  + rnd{2}; skip => />.
  if{2}.
  + exfalso.
    move=> &1 &2 H.
    apply (neg_forall_contra ps{1} lambda{1}).
    + move=> x; smt().
    + smt().
  + auto => />; smt().
qed.

lemma gbfo_le_bfo &m :
    Pr [ GBFO_Find(A).main(lambda) @ &m : res ] <= 
       Pr [ BFO_Find(Red_G(A)).main() @ &m : res ].
proof.
apply (StdOrder.RealOrder.ler_trans (Pr [ GBFO_Find2(A).main(lambda) @ &m : res ])).
+ byequiv (gbfo_find2 A) => //.
byequiv (gbfo_bfo A) => //.
qed.

lemma GFBO_bound &m :
    Pr [ GBFO_Find(A).main(lambda) @ &m : res ] <= 
       8%r*lambda*(qbfoF+1)%r^2.
proof.
apply (StdOrder.RealOrder.ler_trans (Pr [ BFO_Find(Red_G(A)).main() @ &m : res ])).
+ exact (gbfo_le_bfo &m).
exact (red_bound &m).
qed.

end section.

end BF.

theory SecondPreimageBound.

clone import BF.
import Reprogram.
clone import MFinite as MFX with 
  type t <- X,
  theory Support <- MUFF.FinT.

abbrev dx = MFX.dunifin.        
        
qmodule type ROi_t = {
   proc init() : unit
   proc hc( x : X ) : Y
   qproc hq( x : X ) : Y
}.

module RO : ROi_t  = {
   var h : X -> Y
   proc init() = { h <$ dh; }
   proc hc( x : X ) : Y = { return h x; }
   qproc hq( x : X ) : Y = { return h x; }
}.

qmodule type RO_t = { include ROi_t [hq] }.

(* Variant to support history free proofs, 
   takes h as input to init *)
module RO_hf : RO_t  = {
   var h : X -> Y
   proc init(h_in: X -> Y) = { h <- h_in; }
   proc hc( x : X ) : Y = { return h x; }
   qproc hq( x : X ) : Y = { return h x; }
}.


qmodule type SPR_Adv(RO : RO_t) = {
   proc find(x : X) : X
}.


module SPR(A : SPR_Adv) = {
   proc main() : bool = {
       var x,x';
       x <$ dx;
       RO.init();
       x' <@ A(RO).find(x);
       return (x <> x' /\ RO.h x = RO.h x');
   }
}.

(* Main theorem *)

module R_find0 (A : SPR_Adv)  = {
  var gy : X -> Y
  var x0 : X
  var y0 : Y

  module O = {
    proc hc(x : X) = {
      var b;

      b <@ BFO1.hc(x);
      return if !b /\ x <> x0 then gy x else y0;
    }
    qproc hq(x : X) = {
      var b;

      b <@ BFO1.hq(x);
      return if !b /\ x <> x0 then gy x else y0;
    }
  }

  proc find(): bool = {
    var x, y;

    BFO1.init();

    x0 <$ dx;
    y0 <$ dy;

    gy <$ MUFF.dfun (fun _=> dy \ (pred1 y0));

    x  <@ A(O).find(x0);

    y  <@ O.hc(x);
    return (x <> x0 /\ y = y0);
  }
}.

module (R_find (A : SPR_Adv) : BFO_F) (BFO : BFO_t) = {
  include var R_find0(A) [-find]

  module O = {
    qproc hq(x : X) = {
      var b;

      b <@ BFO.hq(x);
      return if !b /\ x <> x0 then gy x else y0;
    }
  }

  proc find(): X = {
    var x;

    x0 <$ dx;
    y0 <$ dy;

    gy <$ MUFF.dfun (fun _=> dy \ (pred1 y0));

    x  <@ A(O).find(x0);
    return (x);
  }
}.

equiv finder_good (A <: SPR_Adv {-BFO1, -R_find0}): 
   R_find0(A).find ~ BFO_Find(R_find(A)).main : ={glob A} ==> res{1} => res{2}.
proc. inline *. wp. 
conseq (_: ={glob A} ==> ={BFO1.h} /\ x{1} = x0{2} /\ R_find0.gy{1} x{1} <> R_find0.y0{1}) => />; 1: by smt().

call (_: ={glob BFO1, glob R_find0}); 1: by sim.
auto => />. 
move =>  ??x0?y0? gy Hgy x. 
rewrite MUFF.dfun_supp  in Hgy.
move: (Hgy x) => /=.
by rewrite supp_dexcepted /= /pred1 /= /#.
qed.

(* The plan: Externalize the function sampling into separate modules *)

lemma SPR_R (A <: SPR_Adv { -BFO0, -BFO1, -R_find0, -RO }) &m:
  Pr[SPR(A).main() @ &m: res] = Pr[R_find0(A).find() @ &m: res].
proof.
byequiv=> //.
proc; inline *.
wp.
call (: forall x, RO.h{1} x = (if !BFO1.h x /\ x <> R_find0.x0 then R_find0.gy x else R_find0.y0){2}).
+ by proc; inline *; auto=> /> &1 &2 /(_ x{2}).
swap {2} 1 1.
seq  1  1: (={glob A} /\ x{1} = R_find0.x0{2}).
+ by auto.
conseq (: forall x, RO.h{1} x = (if !BFO1.h x /\ x <> R_find0.x0 then R_find0.gy x else R_find0.y0){2}).
+ move=> /> &2 hL hR gy y0 ih r.
  rewrite (eq_sym r); congr; rewrite !ih //= /#.

transitivity {1} { RO.h <@ LambdaRepro.left();}
        (true ==> ={RO.h}) (x{1} = R_find0.x0{2} ==> forall (x2 : X), RO.h{1} x2 = if ! BFO1.h{2} x2 /\ x2 <> R_find0.x0{2} then R_find0.gy{2} x2 else R_find0.y0{2}); 1,2: by smt().
+ by inline*;auto.

transitivity {1} { RO.h <@ LambdaRepro.right(x);}
        (true ==> ={RO.h}) (x{1} = R_find0.x0{2} ==> forall (x2 : X), RO.h{1} x2 = if ! BFO1.h{2} x2 /\ x2 <> R_find0.x0{2} then R_find0.gy{2} x2 else R_find0.y0{2}); 1,2: by smt().
(* FIXME: ecall rule is broken + ecall (LambdaReprogram.main_theorem x{2} lambdaP). *)
+ by call Reprogram.main_theorem.

inline *; sp;wp; swap {2} 2 -1. time auto => />.

qed.

section.

declare op q : int.
declare axiom q_ge0 : 0 <= q.


declare qmodule A <: SPR_Adv { -BFO0, -BFO1, -R_find0, -RO }.

declare axiom qb (O <: RO_t) : qbound A(O).find [O.hq : q].

lemma spr_bound (A <: SPR_Adv (* [ find : `{N cA, #RO.h : q} ]*)
                    { -BFO0, -BFO1, -R_find0, -RO }) &m : 
  Pr[ SPR(A).main() @ &m : res ] <= 32%r*lambda*(q+1)%r^2 .
rewrite (SPR_R A &m).

apply (StdOrder.RealOrder.ler_trans (Pr[BFO_Find(R_find(A)).main() @ &m : res]) ( Pr[R_find0(A).find() @ &m : res])). byequiv  (finder_good A) => //. 

move : (find_bound (2*q) _  (R_find(A)) _) => //; 1: by smt(q_ge0). move => O. qbound. smt().
 (* to do : we should only have to prove the ner of queries. 
     NOTE!!!!!!!!!! The counting of queries for this finder should account
    for the fact that whenever you implement an oracle that calls another
    oracle and keeps internal state (not in place) then the semantics 
    are correct if there are implicit state clean up calls to the
    oracle => 1 extra call to clean up, so overall 2q calls. *)
move => H0. 
+ have -> : 32%r * lambda * (q + 1)%r ^ 2 =  8%r * lambda * (2 * q + 2)%r ^ 2; 1: by ring.  apply (StdOrder.RealOrder.ler_trans (8%r * lambda * (2 * q +1)%r ^ 2) (Pr[BFO_Find(R_find(A)).main() @ &m : res])). exact (H0 (R_find(A)) &m).
apply StdOrder.RealOrder.ler_pmul; 1,2,3: by smt(lambda_bound q_ge0 StdOrder.RealOrder.ge0_sqr).
apply StdOrder.RealOrder.ler_pexp => //; smt( q_ge0).

qed.

end section.

end SecondPreimageBound.


