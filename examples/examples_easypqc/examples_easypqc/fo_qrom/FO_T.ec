require import AllCore RealExp Distr DBool List FinType. 
require (****) T_OW2H.
require QLorR.

theory OWPKE.

type msg.
type pkey.
type cph.
type rand.

(**************************************************************)
(*                                                            *)
(*                   PKE Definitions                          *)
(*                                                            *)
(**************************************************************)

op enc : pkey -> msg -> rand -> cph.

op [lossless]kgen : pkey distr.

clone import MUniFinFun with
   type t <- msg.

clone import FinType as FinR with
   type t <- rand.

op [lossless uniform full]md : msg distr.
op [lossless full]rd : rand distr.
op hd = dfun (fun _ => rd).

module type RO_t = {
   proc oC(x : msg) : rand
   qproc o(x : msg) : rand
}.

module RO : RO_t = {
   var h : msg -> rand
   proc init() = { h <$ hd; }
   proc oC(x : msg) : rand = {
      return h x;
   }
   qproc o(x : msg) : rand = {
      return h x;
   }
}.

qmodule type INDAdv = {
   proc dist(pk : pkey, m0 m1 : msg, c : cph) : bool
}.

module INDKPA(A : INDAdv) = {
   proc main() : bool = {
      var b, pk, m0, m1, mb, c, b', r;
      b <$ {0,1};
      pk <$ kgen;
      m0 <$ md;
      m1 <$ md;
      mb <- if b then m1 else m0;
      r <$ rd;
      c <- enc pk mb r;
      b' <@ A.dist(pk, m0, m1,c);
      return b = b';
   }
}.

qmodule type OWAdv = {
   proc find(pk : pkey, c : cph) : msg
}.

module OW(A : OWAdv)  = {
   proc main() = {
      var pk, m, c, m',r;
      pk <$ kgen;
      m <$ md;
      r <$ rd; 
      c <- enc pk m r;
      m' <@ A.find(pk,c);
      return m = m';
   }
}.

qmodule type OWAdv_ROM(O : RO_t) = {
   include OWAdv
}.

module OW_ROM(A : OWAdv_ROM)  = {
   proc main() = {
      var pk, m, c, m',r;
      RO.init();
      pk <$ kgen;
      m <$ md;
      r <@ RO.oC(m); 
      c <- enc pk m r;
      m' <@ A(RO).find(pk,c);
      return m = m';
   }
}.

(***************** LR GAME INDKPA *****************)

module INDKPA0(A : INDAdv) = {
   var m0,m1 : msg
   proc main() : bool = {
      var pk, mb, c, b', r;
      pk <$ kgen;
      m0 <$ md;
      m1 <$ md;
      mb <- m0;
      r <$ rd;
      c <- enc pk mb r;
      b' <@ A.dist(pk, m0, m1,c);
      return b';
   }
}.

module INDKPA1(A : INDAdv) = {
   var m0,m1 : msg
   proc main() : bool = {
      var pk, mb, c, b', r;
      pk <$ kgen;
      m0 <$ md;
      m1 <$ md;
      mb <- m1;
      r <$ rd;
      c <- enc pk mb r;
      b' <@ A.dist(pk, m0, m1,c);
      return b';
   }
}.

clone import QLorR as LorR' with
  type input <- unit.  

section.

  declare qmodule A <: INDAdv {-INDKPA0,-INDKPA1}.

  lemma pr_KPA_LR &m: 
    islossless A.dist => 
    `| Pr[INDKPA1(A).main() @ &m : res] - Pr[INDKPA0(A).main() @ &m : res] | =
     2%r * `| Pr[INDKPA(A).main() @ &m : res] - 1%r/2%r |.
  proof.
    move => A_ll.
    have -> : Pr[INDKPA(A).main() @ &m : res] = 
              Pr[RandomLR(INDKPA1(A), INDKPA0(A)).main() @ &m : res].
    + byequiv (_ : ={glob A} ==> ={res})=> //.
      proc.      
      seq 1 1 : (={glob A, b}); first by rnd.
      if{2}; inline *; wp; call (_: true); auto => /> /#.
    rewrite -(pr_AdvLR_AdvRndLR (INDKPA1(A)) (INDKPA0(A)) &m) 2:/#.
    byphoare => //; proc.
    by call A_ll;islossless.
  qed.

end section.

(**************************************************************)
(*                                                            *)
(*                   IND-KPA => OW                            *)
(*                                                            *)
(**************************************************************)

module Reduction(A : OWAdv) : INDAdv = {
   var m' : msg
   proc dist(pk : pkey, m0 m1 : msg, c : cph) = {
      m' <@ A.find(pk,c);
      return m' = m1;
   }
}.

section.

  declare qmodule A <: OWAdv {-INDKPA1,-INDKPA0}.
  
lemma indkpa1_ow &m : 
   Pr [ INDKPA1(Reduction(A)).main() @ &m : res ] = Pr [ OW(A).main() @ &m : res ].
proof.
byequiv => //.
by proc;inline *;wp;call(_:true);wp;rnd;wp;rnd;rnd{1};auto => /> /#.
qed.

lemma indkpa0_ow &m : 
  islossless A.find =>
  Pr [ INDKPA0(Reduction(A)).main() @ &m : res ] = mu1 md witness.
proof.
move => A_ll.
byphoare => //.
proc;inline *.
swap 9 2; swap 3 7; wp;rnd (fun m => m = Reduction.m').
call(_: true); auto => />.
rewrite kgen_ll /= => pk _ _.
rewrite md_ll /= => m0 _ _.
rewrite rd_ll /= => r _ _ m'.
by rewrite -/(pred1 m') !mu1_uni_ll ?md_uni ?md_ll !md_fu /=.
qed.

lemma main_lr &m : 
   islossless A.find =>
   Pr [ OW(A).main() @ &m : res ]  <= 
    `| Pr [ INDKPA1(Reduction(A)).main() @ &m : res ] - 
        Pr [ INDKPA0(Reduction(A)).main() @ &m : res ] |  + mu1 md witness.
proof. 
move => A_ll.
have -> := indkpa1_ow &m.
have -> := indkpa0_ow &m A_ll.
smt().
qed.

lemma main &m : 
   islossless A.find =>
   Pr [ OW(A).main() @ &m : res ]  <= 
    2%r * `| Pr [ INDKPA(Reduction(A)).main() @ &m : res ] - 
        1%r/2%r |  + mu1 md witness.
proof. 
move => A_ll.
have <- :=  pr_KPA_LR (Reduction(A)) &m _; 1: by islossless.
by have -> := main_lr &m A_ll.
qed.

end section.

end OWPKE.

import OWPKE.
import MUniFinFun.

(**************************************************************)
(*                                                            *)
(*                   Security Proof                           *)
(*                                                            *)
(**************************************************************)

(* Game 1 is OW game but we sample the randomness from
   an independent source. *)

module Game1(A : OWAdv_ROM)  = {
   var m', m : msg
   proc main() = {
      var pk, c,  r, rs;
      RO.init();
      pk <$ kgen;
      m <$ md;
      r <- RO.h m; 
      c <- enc pk m r;
      rs <$ rd;
      RO.h <- fun ms => if ms = m then rs else RO.h ms;
      m' <@ A(RO).find(pk,c);
      return (m' = m);
   }
}.

(* We now use the semi classical lemma to bound the distance to Game 1. *)

clone import T_OW2H as OW2H with
  type X <- msg,
  type Y <- rand,
  type Z <- pkey * cph,
  type W <- msg.
import SemiClassical.

(* This defines the joint distribution that we will
   use to hop from Game1 to Game2. 
   To explore for better bound: don't puncture if m0 = m1. *)
module I : Init = {
  var b : bool
  proc prm() : (msg -> rand) * 
               (msg -> rand) * (msg -> bool) * 
               (pkey * cph) * (msg -> bool) = {
     var pk,c,h,rs,sf;
     h <$ hd;
     pk <$ kgen;
     Game1.m <$ md;
     c <- enc pk Game1.m (h Game1.m);     
     rs <$ rd; 
     sf <- fun _ => rs;
     return (h, sf, 
                fun ms => ms = Game1.m, 
     (pk, c), fun ms => ms = Game1.m);
  }
}.

(* We take the OW adversary and we transform it into an
   attacker against I.  *)
module Awrap(A : OWAdv_ROM, O : G_t) = {
   proc run(pk : pkey, c : cph) : msg = {
      Game1.m' <@ A(O).find(pk,c);
      return Game1.m';
   }
}.


lemma ow2h_hop (A <: OWAdv_ROM {-RO, -G, -H, -I, -Game1}) &m : 
  `| Pr [ OW_ROM(A).main() @ &m : res  ] -
              Pr [ Game1(A).main() @ &m : res] | =
  `| Pr [ A_O(Awrap(A),G(I)).main() @ &m : res]  - 
              Pr [ A_O(Awrap(A),H(I)).main() @ &m : res] |.
proof. 
have -> : Pr [ OW_ROM(A).main() @ &m : res ] = 
          Pr [ A_O(Awrap(A),G(I)).main() @ &m : res].
+ byequiv => //.
  proc;inline*;auto => />.
  call(_: RO.h{1} = G.g{2}); first by sim.
  by proc. 
  auto => />; 1:smt().
  by rnd{2}; auto => /> /#.
have -> : Pr [ Game1(A).main() @ &m : res] = 
          Pr [ A_O(Awrap(A),H(I)).main() @ &m : res].
+ byequiv => //.
  proc;inline*;auto => />.
  call(_: RO.h{1} = fun x => if G.inS{2} x then G.rep{2} x else G.g{2} x); 
     first by proc; auto => />.
  by proc.
  by auto => /> /#.
done.
qed.

(* The proof is completed with two reductions to OW, which are
   very similar. One shows Game1 can be reduced to OW, and the
   other one shows OW2H B is also a OW attacker. *)

module Reduction(A : OWAdv_ROM) : OWAdv  = {
  proc find(pk : pkey, c : cph) : msg = {
      RO.init();
      Game1.m' <@ A(RO).find(pk,c);
      return Game1.m';
  }

}.

section.

declare qmodule A <: OWAdv_ROM {-Game1}.

lemma dprodA ['a 'b 'c] (da: 'a distr) (db:'b distr) (dc:'c distr) :
  da `*` (db `*` dc) = dmap (da `*` db `*` dc) (fun (p:(_ * _) * _) => (p.`1.`1, (p.`1.`2, p.`2))).
proof.
rewrite dmap_dprodE !dprod_dlet !dlet_dlet; apply eq_dlet => // a.
rewrite !dlet_dlet; apply eq_dlet => //= b; rewrite dlet_dunit dlet_unit /= dmap_dlet.
by apply eq_dlet => //= c; rewrite /(\o) dmap_dunit.
qed.

lemma dfun_dmap_up ['u] (d : msg -> 'u distr) (x : msg) :
  is_lossless (d x) =>
  dfun d = 
    dmap (dfun d `*` d x) (fun (p: _ * _) => fun x' => if x = x' then p.`2 else p.`1 x').
proof.
move=> hll; rewrite dfun_dmap.
pose n := index x FinT.enum.
have -> : FinT.enum = take n FinT.enum ++ x :: drop (n + 1) FinT.enum.
+ rewrite -{1}(@cat_take_drop n FinT.enum).
  by congr; rewrite (@drop_nth witness) 1:index_ge0 1:index_mem 2:nth_index ?FinT.enumP.
rewrite map_cat /= djoin_cat djoin_cons.
pose hd := djoinmap d (take n FinT.enum); pose tl := djoinmap d (drop (n + 1) FinT.enum).
rewrite !dmap_dprodE !dmap_dlet dlet_dlet; apply in_eq_dlet => lhd /supp_djoinmap [shd _] /=.
rewrite !dmap_dprodE_swap dmap_dlet !dlet_dlet; apply in_eq_dlet => ltl /supp_djoinmap [stl _] /=.
rewrite eq_sym dlet_swap dlet_dmap; apply eq_dlet => // y.
rewrite dlet_dlet /= /(\o) -(@dlet_cst (d x) (dmap (dunit (lhd ++ y :: ltl)) tofun) hll).
apply eq_dlet => // y_.
rewrite dlet_dmap /dmap !dlet_unit /= /(\o); congr; apply fun_ext => x'.
rewrite /tofun !nth_cat /=.
have <- : index x FinT.enum = size lhd.
+ by rewrite -shd size_takel 2:// /n index_size index_ge0.
case: (x = x') => [<<- //| hne].
have /#: index x' FinT.enum <> index x FinT.enum.
apply/negP => h; apply hne.
by rewrite -(@nth_index x x FinT.enum) 1:FinT.enumP -(@nth_index x x' FinT.enum) 1:FinT.enumP h.
qed.

lemma dist_match m: 
  (dlet hd
     (fun (h : msg -> rand) =>
        dmap rd (fun (rs0 : rand) => (fun (ms : msg) => if ms = m then rs0 else h ms, h m)))) =
  (dlet hd (fun (h : msg -> rand) => dmap rd (fun (r0 : rand) => (h, r0)))).
proof.
have  /= <- := dmap_dprodE_swap rd hd (fun (hr : _ * _) => (hr.`2,hr.`1)).
have  /= <- := dmap_dprodE_swap rd hd (fun (hr : _ * _) => (fun ms => if ms = m then hr.`1 else hr.`2 ms, hr.`2 m)).
rewrite /hd {2}(dfun_dmap_up (fun _ => rd) m) /= -/hd; 1: by apply rd_ll.
rewrite -{2}(dmap_id rd) dmap_dprod /= dmap_comp  /= /(\o) /=.
rewrite dprodA dmap_comp  /= /(\o) /=.
rewrite (dprodC (rd `*` hd)) dmap_comp  /= /(\o) /=.
rewrite {2}(dprodC rd hd). 
rewrite -{2}(dmap_id rd) dmap_dprod /= dmap_comp  /= /(\o) /=.
rewrite !dmap_dprodE; congr => /=; apply fun_ext => r.
have  /= := dmap_comp (fun (hr : _*_) => (fun ms => if m = ms then hr.`2 else hr.`1 ms)) (fun (y : msg -> rand) => (fun (ms : msg) => if m = ms then r else y ms, y m)) (hd `*` rd) .
rewrite /(\o) /=.
have -> : (fun (x : (msg -> rand) * rand) => (fun (ms : msg) => if m = ms then r else if m = ms then x.`2 else x.`1 ms, x.`2)) = 
(fun (y : (msg -> rand) * rand) => (fun (x' : msg) => if m = x' then r else y.`1 x', y.`2)) by apply fun_ext => x /#.
move => <-.
have  /=  <- := dfun_dmap_up (fun _ => rd) m _ => /=; 1: by apply rd_ll.
by rewrite -/hd;congr; rewrite fun_ext => */#.
qed.

(* The games match whenever the reduction tries to win KPA *)
lemma reduction_works &m : 
   (forall (O <: RO_t), islossless O.o => islossless O.oC => islossless A(O).find) =>
     Pr [ OW(Reduction(A)).main() @ &m : res ] = 
      Pr [ Game1(A).main() @ &m : res ].
proof.
move => A_ll. 
byequiv => //. 
proc; inline *.
swap{2} [2..3] -1; seq 2 2 : (#pre /\ ={pk} /\ m{1} = Game1.m{2}); 1: by auto.
swap {1} 5 -4;swap{2} 4 -2. 
wp;call(_: ={glob RO}); 1: by sim.
by proc.
swap {1} 3 1; swap {2} 4 1.
wp 2 4; conseq (_: ={r,RO.h});1: smt().
rnd : *0 *0; auto => />. 
by move => &2;rewrite dist_match //=.
qed.

end section.

(* Now we complete the proof by relating the probability that the
  adversary B works in the SC lemma to OW security; this
  argument is very similar to the one above *)
module Reduction2(B : B_t) : OWAdv  = {
  var r : rand (* for transitivity *)
  proc find(pk : pkey, c : cph) : msg = {
      RO.init();
      B_O.x <@ B(RO).find(pk,c);
      return B_O.x;
  }

}.

section.

declare qmodule A <: OWAdv_ROM.

declare qmodule B <: B_t {+Awrap(A)}.

lemma reduction_works2 &m : 
   Pr [ OW(Reduction2(B)).main() @ &m : res ] = 
   Pr[ B_O(B, H(I)).main() @ &m :  res ].
proof.
byequiv => //. 
proc; inline *.
swap{2} [2..3] -1; seq 2 2 : (#pre /\ ={pk} /\ m{1} = Game1.m{2}); 1: by auto.
swap {1} 5 -4;swap{2} 3 -2. 
wp;call(_: RO.h{1} = fun x => if G.inS{2} x then G.rep{2} x else G.g{2} x ); 1: by proc; auto. 
proc. trivial.
sp;wp;conseq (: _ ==> r{1} = h{2} Game1.m{2} /\ RO.h{1} = fun (x : msg) => if x = Game1.m{2} then rs{2} else h{2} x); 1: by smt().
transitivity {2} { rs <$ rd;
                   h <$ hd;
                   Reduction2.r <- h Game1.m;
                   h <- fun (x : msg) => if x = Game1.m then rs else h x;}
           (={glob B,pk} /\ m{1} = Game1.m{2} ==> RO.h{1} = h{2} /\ 
                                                  r{1} = Reduction2.r{2})
           (={glob B,pk,Game1.m} ==> Reduction2.r{1} = h{2} Game1.m{2} /\
                     h{1} = fun (x : msg) => if x = Game1.m{2} then rs{2} else h{2} x);1,2,4: by auto => />/#. 
swap {2} 1 1.
rnd : *0 *0; auto => />.
move => &2; rewrite dist_match /=.
by auto => />.
qed.

end section.

(* Main theorem *)

section.

declare qmodule A <: OWAdv_ROM {-Game1, -G, -H, -I,-INDKPA1,-INDKPA0}.

(* Main theorems: the reduction is the explicit Find, so there is
   no existential over B. *)
lemma main_theorem_ow &m (dq : int) (dc:int) : 
  let d = dq + dc in
  (forall (O <: RO_t), islossless O.o => islossless O.oC => islossless A(O).find) =>(*
  (forall (O <: Gi_t), hoare[ A_O(Awrap(A), Count(O)).main : true ==> Count.ch <= d])*)
  (forall (O <: Gi_t), qbound A(O).find [O.o : dq])  => (forall (O <: Gi_t), hoare [A_O(Awrap(A),Count(O)).main : true ==> Count.ch <= dc] ) =>
  (forall (O <: RO_t) (A0 <: A_t), islossless O.o => islossless O.oC =>
   (forall (O0 <: RO_t), islossless O0.o => islossless O0.oC => islossless A0(O0).run)  =>
      islossless Find(A0)(O).find) /\
  Pr[ OW_ROM(A).main() @ &m : res ] <= 
       Pr [ OW(Reduction(A)).main() @ &m : res]  + 
      4%r * d%r *  sqrt (Pr [ OW(Reduction2(Find(Awrap(A)))).main() @ &m : res]).
move => d_sum A_ll A_cnt A_cnt2.
have B_adv := ow2hsc1h (I) (Awrap(A)) &m dq dc _ _.
+ by move => O O_ll OC_ll;islossless; apply (A_ll O O_ll).
(*+ by apply A_cnt.*)
+move => O; split. by qbound.
apply (A_cnt2 O).
split.
+ move => O A0 HO HOC Awll. apply (Loss_Find O A0 HO HOC).
  move => O0 HO0. apply (Awll O0 HO0).
have H0 := ow2h_hop A &m.
have H1 := reduction_works A &m A_ll.
have H2 := reduction_works2 A (Find(Awrap(A))) &m.
by smt().
qed. 

op eps_msg = mu1 md witness.

lemma main_theorem &m (dq:int) (dc:int) : 
  let d = dq + dc in
  0 <= dq /\ 0 <= dc  =>
  (forall (O <: RO_t), islossless O.o => islossless O.oC => islossless A(O).find) =>
  (* (forall (O <: Gi_t), hoare[ A_O(Awrap(A), Count(O)).main : true ==> Count.ch <= d]) =>*)
  (forall (O <: Gi_t), qbound A(O).find [O.o : dq]) => (forall (O <: Gi_t), hoare [A_O(Awrap(A),Count(O)).main : true ==> Count.ch <= dc] ) =>
  Pr[ OW_ROM(A).main() @ &m : res ] <= 
    2%r * `| Pr [ INDKPA(OWPKE.Reduction(Reduction(A))).main() @ &m : res ] -  1%r/2%r | + 
      4%r * d%r *  
         sqrt (2%r * `| Pr [ INDKPA(OWPKE.Reduction(Reduction2(Find(Awrap(A))))).main() @ &m : res ] -  1%r/2%r | + eps_msg) 
             + eps_msg.
proof.
move => d_sum d_ge0 A_ll A_cnt A_cnt2.
have [B_ll B_adv]  := main_theorem_ow &m dq dc A_ll A_cnt A_cnt2.
have H1 /= := OWPKE.main (Reduction(A)) &m _.
+ islossless;1:by apply (A_ll RO); islossless; rewrite /hd dfun_ll /=; apply rd_ll.
     by rewrite /hd dfun_ll /=;1:by apply rd_ll.
have H2 /= := OWPKE.main (Reduction2(Find(Awrap(A)))) &m _.
+ islossless.
  +  apply (B_ll RO (Awrap(A))); 1,2: by islossless.
     + move => O0 Ooll OOll; islossless;  apply (A_ll O0 Ooll OOll).
     by rewrite /hd dfun_ll /=;1:by apply rd_ll.
by smt(ge0_sqrt rpow_hmono).
qed.

end section.

