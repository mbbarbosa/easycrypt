(* ---------------------------------------------------------------------------------------------- 
   
   Verification of the proof of the Fiat-Shamir transform
   using lossy identification schemes by
   Eike Kiltz and Vadim Lyubashevsky and Christian Schaffner 
   in https://eprint.iacr.org/2017/916  
   
   ---------------------------------------------------------------------------------------------- *)
require import Int Real List FSet Distr DBool RealExp.
require QDigitalSignaturesRO T_QROM.

require import IdentificationS.
import LossyIDS.
import IDS.
(* *********************************************************************** *)
(*                      IDS-based Signatures                               *)
(* *********************************************************************** *)


(* ********************* Cloning Signature Theory ************************ *) 

(* Defining used types for:
   - Messages
   - Signatures
   and defining an (abstract) bound on the number of signature queries  *)
type M.
type Sig = W*Z.
(*  bound on number of sig queries *)
op qs_bound : int.
(* bound on number of ro queries *)
op ro_bound : int.
axiom gez_sb : 0 <= qs_bound.
axiom gez_qrob : 0 <= ro_bound.

clone import QDigitalSignaturesRO as DSS with 
type pk_t <- PK,
type sk_t <- SK,
type msg_t <- M,
type sig_t <- Sig,
type RO.from = W*M,
type RO.hash = C,
op RO.dhash = dC,
op Stateless.q_efcma <- qs_bound
 proof Stateless.ge0_qefcma by rewrite gez_sb.

import DSS.Stateless.
import DSS.Stateless_RO.
import DSS.RO.

(* ******** Defining the signature scheme (generic FS signature) ************* *)
module (IDS_Sig (P: Prover, V:Verifier) : Scheme_RO) (O:QRO) : Scheme = {
  proc keygen() : PK*SK = {
    var sk, pk;
    (pk,sk) <@ P.keygen();
    return (pk,sk);
  }
  proc sign(sk:SK,m:M) : Sig = {
    var w,c,z;

    w <@ P.commit(sk);
    c <@ O.hc ((w,m));
    z <@ P.response(sk,c);
    return (w,z);
  }
  proc verify(pk:PK, m:M, s:Sig):bool = {
    var result,c,w,z;
    (w,z) <- s;
    c <@ O.hc((w,m));
    result <@ V.verify(pk,w,c,z);
    return result; 
  }
}.

theory T1.

(* ********************* IDS based on operators ****************** *) 

(* This will simplify the proof here but may render it less
   generic. Will have to see if this is usable. *)
(*
op verify : PK -> W -> C -> Z -> bool.
op dC : C distr = dhash.

module V = { 
  proc challenge(w:W, pk:PK): C = { 
    var c;
    c <$ dC;
    return c;
  }

  proc verify(pk:PK, w:W, c:C, z:Z): bool = {
    return verify pk w c z;
  }
}.


op keygen : (PK * SK) distr.
op commit : SK -> (W * Pstate) distr.
op response : SK -> C -> Pstate -> Z.

module P = {

  var pstate : Pstate

  proc keygen(): PK*SK = { 
    var ks;
    ks <$ keygen;
    return ks;
  } 
  
  proc commit(sk:SK): W = { 
    var w;
    (w, pstate) <$ commit sk;
    return w;
  }
    
  proc response(sk:SK, c:C): Z = {
    return response sk c pstate;
  }

}.
*)
(*****  Cloning theory for reprogrammable QROMs **************)
(* -- tricky part: Aligning with the QROM definition used in 
                   the signature theory                      *)
(*
require T_Repro. 
clone import T_Repro with
  (* theory QROM <- DSS.RO,*)
  type QROM.from = DSS.RO.from,
  type QROM.hash = DSS.RO.hash,
  op QROM.dhash =  DSS.RO.dhash,
  theory QROM.MUFF <- MUFF,
  type side <- Pstate,
  op rep_ctr = qs_bound,
  op query_ctr = qs_bound + ro_bound + 1.
*)
require import AllCore List Int Distr RealExp SmtMap FinType StdOrder StdBigop.
(*---*) import Bigreal.BRA Bigreal RField RealOrder.

type side = Pstate.

type pT = (from * side) distr.
const rep_ctr : int = qs_bound.
const query_ctr : int = qs_bound + 1 + ro_bound .
axiom rep_ctr_ge0 : 0 <= rep_ctr.
axiom query_ctr_ge0 : 0 <= query_ctr.

op p_max(d : pT) =
 listmax Real.(<=) 0%r (map (fun x => mu d (fun p : _ * _ => x = p.`1)) MUFF.FinT.enum).

lemma p_maxE (p:pT) (x: from) : mu p (fun p : _ * _ => x = p.`1) <= p_max p.
proof.
  apply listmax_gt_in.
  + by apply ler_trans. + by apply ler_total.
  apply mapP; exists x => //=; apply MUFF.FinT.enumP.
qed.

lemma p_max_ge0 (p:pT) : 0%r <= p_max p.
proof. have := (p_maxE p witness); smt(mu_bounded). qed.

const p_max_bound : real.

module type QRO_ri = {
    include QRO_i
    proc set(x : from, Y : hash) : unit
}.

module type QRO_r = {
    include QRO_ri [-init]
}.

(*
/!\ We remove this may break KLS  
*)

module Rep_QRO : QRO_ri = {

   var f : from -> hash
   var prog_list : (from*hash) list  
   var ch : int 

   proc init() : unit = {
     prog_list <- [];
     ch <- 0;
     f <$ dfhash;
   }

   proc hc (x: from) = { 
     var c;
     var tmp;     

     ch <- ch + 1; 
     tmp <- assoc prog_list x;
     c <- if tmp = None then f x else oget tmp;
     return c; 
   }

   qproc hq (x: from) = { 
     var c;
     var tmp;     

     tmp <- assoc prog_list x;
     c <- if tmp = None then f x else oget tmp;
     return c; 
   }
   proc set (x : from, y: hash) : unit = {
     prog_list <- (x,y)::prog_list;
   }
}.

module Wrapped_QRO (O: QRO) : QRO_ri = {
   var prog_list : (from*hash) list  
   var ch : int 

   proc init() : unit = {
     prog_list <- [];
     ch <- 0;
   }

   proc hc (x: from) = { 
     var c;
     var tmp;     

     ch <- ch + 1; 
     tmp <- assoc prog_list x;
     c <@ O.hc (x); 
     c <- if tmp = None then c else oget tmp;
     return c; 
   }

   qproc hq (x: from) = { 
     var c;
     var tmp;     

     tmp <- assoc prog_list x;
     c <@ O.hq (x); 
     c <- if tmp = None then c else oget tmp;
     return c; 
   }

   proc set (x : from, y: hash) : unit = {
     prog_list <- (x,y)::prog_list;
   }
}.

module type RepO_ti = {
    proc init(b : bool) : unit
    proc repro(p : pT) : from*side
}.

module type RepO_t = {
    include RepO_ti [-init]
}.

module RepO(QRO: QRO_r)   : RepO_ti = {
    var ctr : int
    var b : bool
    var se : bool

    proc init (in_b : bool) : unit = {
        ctr <- 0;
        b <- in_b;
        se <- true;
    }

    proc repro(p: pT) : from*side = {
        var x,y,s;
        se <- if p_max p <= p_max_bound then se else false;
        ctr <- ctr + 1;
        (x,s) <$ p;
        if (b) {
            y <$ dhash;
            QRO.set(x,y);
        } 
        return (x,s);
    }
}.

qmodule type DistA (RO: QRO, O: RepO_t) = {
    proc distinguish ( ) : bool {RO.hc, RO.hq, O.repro}
}.

module ReproGame (RO: QRO_i, A: DistA) = {
   module Wrap = Wrapped_QRO(RO)
   module O = RepO(Wrap)
 
   proc main (b: bool) : bool = {
        var b';
        RO.init();
        Wrap.init();
        O.init(b);
        b' <@ A(Wrap, O).distinguish();
        return (b');
    } 
}.


axiom qrom_reprogramming qhq &m 
   (* The restriction implies that A can not access glob of
       Wrapped_QRO, RepO,  QRO *)
   (A <: DistA {-ReproGame}): qbound A(Wrapped_QRO(QRO), RepO(Wrapped_QRO(QRO))).distinguish [Wrapped_QRO(QRO).hq : qhq] /\
   hoare[ReproGame(QRO,A).main : 
      Wrapped_QRO.ch = 0 /\ RepO.ctr = 0 /\ RepO.se 
     ==> Wrapped_QRO.ch + qhq <= query_ctr /\ 
     RepO.ctr <= rep_ctr /\ RepO.se]
  =>
 `|Pr[ReproGame(QRO,A).main(false) @ &m:res]
 - Pr[ReproGame(QRO,A).main(true) @ &m:res]|
  <= (3%r/2%r) * rep_ctr%r * sqrt (query_ctr%r*p_max_bound). 

(* ----------------------------------------------------------------------*)
(*                           Start proof                                 *)
(* ----------------------------------------------------------------------*)

 (* The following is the actual reduction that can break EF_KOA using 
   an EF_CMA adversary. The first module is the sign oracle the reduction 
   implements, and the second module is the reduction itself. *)

module (CMA_KOA_Red_Oracle (Sim : HVZK_Sim, O: QRO_r): SOracle_CMA)  = {    
    include var BaseOracle

    var pk: PK

    proc init(pki: PK) : unit = {
      pk <- pki;
      qs <- [];
    }

    proc sign(m: M) : Sig = {
      var sig: Sig;
      var w,c,z;

      qs <- rcons qs m;
      (w, c, z) <@ Sim.get_trans(pk);
      O.set((w,m),c);
      return (w,z);      
    }
}.

 (* The actual reduction. (This builds step-wise, 
    see the reduction below for the steps)
  *)
module (KOA_Forger (A : Adv_EFCMA_RO, Sim : HVZK_Sim): Adv_EFKOA_RO) (RO: QRO) = {
    
    module R = Wrapped_QRO(RO)
    module O = CMA_KOA_Red_Oracle(Sim, R)
    module A = A(R,O)

    proc forge(pk:PK) : (M*Sig) = {
      var m': M;
      var sig': Sig;

      R.init();
      O.init(pk);
      (m', sig') <@ A.forge(pk);
      return (m',sig'); 
    }
  }.

(* -------------- Reduction to HVZK --------------------- *)
(* First part: The oracle. Uses a transcript oracle  *)
module (OracleRed_HVZK ( OSim : HVZK_Oracle ) : SOracle_CMA)  = {
    include var BaseOracle

    proc init() : unit = {
      qs <- [];
    }

    proc sign(m: M) : Sig = {
      var sig: Sig;
      var w,c,z;

      qs <- rcons qs m;
      (w, c, z) <@ OSim.get_trans();
      Rep_QRO.set((w,m),c);
      return (w,z);      
    }
}.


(* Reduction: Simulates Game3 or Game4 to depending on the given oracle *)
module (Red_HVZK ( A : Adv_EFCMA_RO) : HVZK_Distinguisher) (OSim: HVZK_Oracle) = {
  module R = Rep_QRO
  module O = OracleRed_HVZK(OSim)
  module A = A(R,O)

  proc distinguish (pk: PK): bool = {
      var m': M;
      var sig': Sig;
      var is_valid: bool;
      var is_fresh: bool;
      var w', c', z', nrqs;

      R.init();
      O.init();
      (m', sig') <@ A.forge(pk);
      (w', z') <- sig'; 
      c' <@ R.hc (w',m');
      is_valid <- verify pk w' c' z';
      is_fresh <@ O.fresh(m');
      nrqs <@ O.nr_queries();

      return is_valid /\ is_fresh /\ nrqs <= qs_bound;
  }
}.

(* Old approach to bound number of queries. 
We should actually solve this using the cost logic *)

module (Wrap_SO (O: Oracle_CMA) : Oracle_CMA) (S: Scheme) = {
  include O(S) [fresh, nr_queries]
  
  var qc : int
  
  proc init(sk: SK) = {
    O(S).init(sk);
    qc <- 0;
  }
  
  proc sign(m : M) : Sig = {
    var sig;
    
    qc <- qc + 1;
    sig <@ O(S).sign(m);
    
    return sig;
   }
}.

module Wrap_RO (O: QRO (*_i*)) : QRO_i = {
  var qc : int
  
  proc init() : unit ={
    qc <- 0;
   (* O.init(); *)
  }
  
  proc hc( x : W*M ) : C = {
    var y;
    
    qc <- qc + 1;
    y <@ O.hc(x);
    
    return y;
    }

  qproc hq = O.hq

}.

section.


(* For all adversaries A ... *)
declare qmodule A <: Adv_EFCMA_RO {-QRO, -Rep_QRO, -RepO, -O_CMA_Default, -P, -V, -HVZK_HE_Oracle, -HVZK_Sim_Oracle, -CMA_KOA_Red_Oracle, -Wrapped_QRO, -OracleRed_HVZK, -Wrap_SO, -ReproGame, -RepO }.
print Adv_EFCMA_RO.
(* For all simulators Sim ... *)
declare module Sim <: HVZK_Sim {-QRO, -Rep_QRO, -O_CMA_Default, -P, -V, -A, -HVZK_HE_Oracle, -HVZK_Sim_Oracle, -CMA_KOA_Red_Oracle, -Wrapped_QRO, -OracleRed_HVZK, -Wrap_SO}.    
(* Old approach to bound number of queries. 
We should actually solve this using the cost logic *)
(* TODO: This axiom is not always realizable as is *)


(*
declare module SO <: Oracle_CMA {-A}.
declare qmodule RO <: QRO_i {-A}.*)

declare axiom qbound1: forall (SO <: Oracle_CMA {-A}) (RO <: QRO_i {-A}),qbound A(RO, Wrap_SO(SO,IDS_Sig(P, V, RO))).forge [RO.hq : ro_bound].

declare axiom A_query_bound:
 (forall (SO <: Oracle_CMA {-A}) (RO <: QRO_i {-A}),
 hoare[ A(RO, Wrap_SO(SO,IDS_Sig(P, V, RO))).forge : 
     Wrap_SO.qc = 0
     ==>  Wrap_SO.qc <= qs_bound]).



(* ----------------------------------------------------------------------*)
(*                            First game hop:                            *)
(* Simply replace the generic game by one that uses our scheme           *)
(*             (Oracle is defined above)                                 *)
(* ----------------------------------------------------------------------*)

(* CMA oracle for EF-CMA game that is tailored to the given IDS_Sig 
   (First game hop switches from default orcale to this one) *)
 module (Oracle1_CMA : Oracle_CMA) (S : Scheme)  = {
    include var BaseOracle
    import var O_CMA_Default 

    proc init(ski: SK) : unit = {
      sk <- ski;
      qs <- [];
    }

    proc sign(m: M) : Sig = {
      var pstate;
      var sig: Sig;
      var w,c,z;

      qs <- rcons qs m;
      (w, pstate) <$ commit sk;
      c <@ Rep_QRO.hc(w,m);
      z <- response sk c pstate;
      return (w,z);      
    }
  }.

 
(*   *)   
lemma hop1 &m : 
  Pr [EF_CMA_RO(IDS_Sig(P, V), A, QRO, O_CMA_Default).main() @ &m : res] =
  Pr [EF_CMA_RO(IDS_Sig(P, V), A, Rep_QRO, Oracle1_CMA).main() @ &m : res].
proof.
  byequiv => //; proc; inline *; auto.
  call (_: ={glob O_CMA_Default} /\ QRO.h{1} = Rep_QRO.f{2} /\ Rep_QRO.prog_list{2} = []).
  + proc. inline *. by auto => />.
  + proc. by auto.
  auto => />.

qed.

(* ----------------------------------------------------------------------*)
(*                           Second game hop:                            *)
(* First real modification of oracle: First sample c, then reprogram RO  *)
(*                                                                       *)
(* ----------------------------------------------------------------------*)

(* Second SIGN oracle: First samples challenge, then programs the QRO. This
   handles the reprogramming bound  *)
module (Oracle2_CMA : Oracle_CMA) (S : Scheme)  = {
    include var BaseOracle
    import var O_CMA_Default

    proc init(ski: SK) : unit = {
      sk <- ski;
      qs <- [];
    }

    proc sign(m: M) : Sig = {
      var pstate;
      var sig: Sig;

      var w,c,z;
      qs <- rcons qs m;
      (w, pstate) <$ commit sk;
      (* new part: first sample c, then program Rep_QRO *) 
      c <$ dC; 
      Rep_QRO.set((w,m),c);
      z <- response sk c pstate;
      return (w,z);      
    }
}.

(* *** Core of the reduction to reprogramming game: Oracle used by the 
       reduction (distinguisher) that lets the RepO-Oracle O handle the 
       computation of the commitment and computation of the challenge. 
*)
module (Distinguisher_Oracle (RO: QRO, O: RepO_t) : Oracle_CMA) (S : Scheme)  = {
    include var BaseOracle
    import var O_CMA_Default

    proc init(ski: SK) : unit = {
      sk <- ski;
      qs <- [];
    }

    proc sign(m: M) : Sig = {
      var pstate;
      var sig: Sig;
      var p : pT;
      var c,z,wm, w;

      qs <- rcons qs m;       
      p <- dmap (commit sk) (fun (x:W*Pstate) => ((x.`1,m),x.`2));
      (wm, pstate) <@ O.repro(p);
      w <- wm.`1;
      c <@ RO.hc (w, m);
      z <- response sk c pstate;
      return (w,z);      
    }
}.

(* Necessary as we are given an already initialized oracle that we want to hand over to the signature game. So we have to add an empty init() method. *)
module DummyRO (RO : QRO) : QRO_i = {
   include RO
   proc init() = {}
}.

(* Adversary-level query bound. The reprogramming check is assumed never to
   fail, i.e. RepO.se is preserved; this is the commitment assumption seen
   from the adversary side. *)
declare axiom A_query_bound1 :
 hoare[ A(DummyRO(Wrapped_QRO(QRO)),
 Wrap_SO(Distinguisher_Oracle(Wrapped_QRO(QRO), RepO(Wrapped_QRO(QRO))),
IDS_Sig(P, V, DummyRO(Wrapped_QRO(QRO))))).forge :
   Wrapped_QRO.ch = 0 /\ Wrap_SO.qc = 0 /\ RepO.ctr = 0 /\ RepO.se
   ==> Wrapped_QRO.ch <= qs_bound /\ RepO.ctr <= qs_bound /\ RepO.se ].

(* Previous proof of A_query_bound1, from before it was turned into an axiom.
   It is for the older statement, which has no RepO.se conjunct.

hoare A_query_bound1: A(DummyRO(Wrapped_QRO(QRO)),
  Wrap_SO(Distinguisher_Oracle(Wrapped_QRO(QRO), RepO(Wrapped_QRO(QRO))),
IDS_Sig(P, V, DummyRO(Wrapped_QRO(QRO))))).forge : Wrapped_QRO.ch = 0 /\ Wrap_SO.qc = 0 /\ RepO.ctr = 0  ==> Wrapped_QRO.ch <= qs_bound /\ RepO.ctr <= qs_bound.
proof.
 conseq ( : _ ==> Wrapped_QRO.ch = Wrap_SO.qc /\ RepO.ctr = Wrap_SO.qc )
        ( : _ ==> Wrap_SO.qc <= qs_bound ); 1,2: smt().
 + conseq ( : Wrap_SO.qc = 0 ==> _); 1: smt().
   apply (A_query_bound (Distinguisher_Oracle(Wrapped_QRO(QRO), RepO(Wrapped_QRO(QRO)))) (DummyRO(Wrapped_QRO(QRO))) ).
 + proc (Wrapped_QRO.ch = Wrap_SO.qc /\ RepO.ctr = Wrap_SO.qc); 1,2: smt().
  + proc. swap 1 1. wp. inline *. wp. seq 7 : (Wrapped_QRO.ch = Wrap_SO.qc /\ RepO.ctr = Wrap_SO.qc + 1). rnd. auto. if; by auto.
  + proc. inline *. by auto.
qed.
*)

(* The actual reduction to the reprogramming game: 
   It is just running the signature game with the above oracle 
   in place of the signing oracle *) 
local module  D (* ( A:  Adv_EFCMA_RO)*) (RO: QRO, O: RepO_t) = {
   proc distinguish = EF_CMA_RO(IDS_Sig(P, V), A, DummyRO(RO), Wrap_SO(Distinguisher_Oracle(RO, O))).main
}.

lemma hop2 &m : 
    `|Pr [EF_CMA_RO(IDS_Sig(P, V), A, Rep_QRO, Oracle1_CMA).main() @ &m : res] -  
      Pr [EF_CMA_RO(IDS_Sig(P, V), A, Rep_QRO, Oracle2_CMA).main() @ &m : res]| <= 
       (3%r/2%r) * rep_ctr%r * sqrt (query_ctr%r*p_max_bound).
proof.
(* We prove the lemma by first proving the following in two steps:
   `|Pr [EF_CMA_RO(IDS_Sig(P, V), A, Rep_QRO, Oracle1_CMA).main() @ &m : res] -  
    Pr [EF_CMA_RO(IDS_Sig(P, V), A, Rep_QRO, Oracle2_CMA).main() @ &m : res]|
   = 
   `|Pr[ReproGame(QRO, D).main(false) @ &m:res]
   - Pr[ReproGame(QRO, D).main(true) @ &m:res]|.
*)
have -> : 
   Pr[EF_CMA_RO(IDS_Sig(P, V), A, Rep_QRO, Oracle1_CMA).main() @ &m : res] 
    = Pr[ReproGame(QRO,D).main(false) @ &m:res].
byequiv =>//. proc. inline {1} 2. wp. inline{2} 4. inline{2} 5. auto. 
seq 1 4 : ( #pre /\ RepO.b{2} = false /\
              ={prog_list}(Rep_QRO,Wrapped_QRO(QRO)) /\ Rep_QRO.f{1} = QRO.h{2} /\ Rep_QRO.prog_list{1} = []). inline*. by auto => />.
inline*. wp. call (_ : RepO.b{2} = false /\ ={glob O_CMA_Default} /\ ={prog_list}(Rep_QRO,Wrapped_QRO(QRO)) /\ Rep_QRO.f{1} = QRO.h{2} /\ Rep_QRO.prog_list{1} = []).
+ proc. inline {2} 2. inline {2} 5. rcondf {2} 9. 
  + by move => *; auto.
  conseq />. wp. inline {2} 11. wp.  call ( _ :  ={prog_list}(Rep_QRO,Wrapped_QRO(QRO)) /\ Rep_QRO.f{1} = QRO.h{2} /\ Rep_QRO.prog_list{1} = []). by auto => />.
wp. rnd (fun (x:W*Pstate) => ((x.`1,m{2}),x.`2)) (fun (x: (W*M)*Pstate) => (x.`1.`1,x.`2)). auto => />. move => &2 . do split. 
  + by move => xsR h; have h0 := supp_dmap(commit  O_CMA_Default.sk{2}) (fun (x0 : W * Pstate) => ((x0.`1, m{2}), x0.`2)) xsR; smt ().
  + move => *. split. 
    + move => x h. rewrite dmap1E. congr. rewrite / pred1 /(\o)/=; have h0 := supp_dmap(commit  O_CMA_Default.sk{2}) (fun (x0 : W * Pstate) => ((x0.`1, m{2}), x0.`2)) x; rewrite fun_ext => x0; smt().
  + move => h wps h0. split. 
    + by have h1 := supp_dmap(commit  O_CMA_Default.sk{2}) (fun (x0 : W * Pstate) => ((x0.`1, m{2}), x0.`2))((wps.`1, m{2}), wps.`2); smt ().
    + by have h1 := supp_dmap(commit  O_CMA_Default.sk{2}) (fun (x0 : W * Pstate) => ((x0.`1, m{2}), x0.`2))((wps.`1, m{2}), wps.`2); smt ().
+ proc. inline *. by auto => />. 
+ auto => />.
have -> : 
   Pr[EF_CMA_RO(IDS_Sig(P, V), A, Rep_QRO, Oracle2_CMA).main() @ &m : res] 
    = Pr[ReproGame(QRO,D).main(true) @ &m:res].
byequiv =>//. proc. inline {1} 2. wp. inline{2} 4. inline{2} 5. auto. 
seq 1 4 : ( #pre /\ RepO.b{2} = true /\
              ={prog_list}(Rep_QRO,Wrapped_QRO(QRO)) /\ Rep_QRO.f{1} = QRO.h{2}). inline*. auto => />.
inline*. wp. call (_ : RepO.b{2} = true /\ ={glob O_CMA_Default} /\ ={prog_list}(Rep_QRO,Wrapped_QRO(QRO)) /\ Rep_QRO.f{1} = QRO.h{2}).
+ proc. inline {2} 2. inline {2} 5. rcondt {2} 9. 
  + by move => *; auto.
  conseq />. wp. inline {2} 13. wp. inline {1} 4.  inline {2} 10. inline{2} 18. wp. rnd. rnd (fun (x:W*Pstate) => ((x.`1,m{2}),x.`2)) (fun (x: (W*M)*Pstate) => (x.`1.`1,x.`2)). auto => />. move => &2 . do split. 
  + by move => xsR h; have h0 := supp_dmap(commit  O_CMA_Default.sk{2}) (fun (x0 : W * Pstate) => ((x0.`1, m{2}), x0.`2)) xsR; smt ().
  + move => *. split. 
    + move => x h. rewrite dmap1E. congr. rewrite / pred1 /(\o)/=; have h0 := supp_dmap(commit  O_CMA_Default.sk{2}) (fun (x0 : W * Pstate) => ((x0.`1, m{2}), x0.`2)) x; rewrite fun_ext => x0; smt().
  + move => h wps h0. split. 
    + by have h1 := supp_dmap(commit  O_CMA_Default.sk{2}) (fun (x0 : W * Pstate) => ((x0.`1, m{2}), x0.`2))((wps.`1, m{2}), wps.`2); smt ().
    + have h1 := supp_dmap(commit  O_CMA_Default.sk{2}) (fun (x0 : W * Pstate) => ((x0.`1, m{2}), x0.`2))((wps.`1, m{2}), wps.`2); smt ().
+ proc. inline *. by auto => />. 
+ auto => />. 
apply (qrom_reprogramming (ro_bound) &m D _). 
split. 
+ qbound. smt(gez_qrob). 
(* ******************************** *)
(* This is rather a mess right now. 
   The wrapped oracles are currently 
   forced in in a lazy manner which 
   does not work.                   *)
(* ******************************** *)

proc. inline *. wp. 
call (A_query_bound1). auto. rewrite /query_ctr /rep_ctr.
smt(gez_sb gez_qrob).
qed.

(* ----------------------------------------------------------------------*)
(*                           Third game hop:                             *)
(* Second modification of oracle:                                        *)
(*             use Honest_Execution to obtain transcript                 *)
(* ----------------------------------------------------------------------*)

(* new SIGN oracle *)
local module (Oracle3_CMA : SOracle_CMA)  = {
    include var BaseOracle
    var sk: SK
    var pk: PK
    
    module HE = Honest_Execution(P,V)

    proc init(pki: PK, ski: SK) : unit = {
      pk <- pki;
      sk <- ski;
      qs <- [];
    }

    proc sign(m: M) : Sig = {
      var sig: Sig;
      var w,c,z;

      qs <- rcons qs m;
      
      (* new part: instead of computing w,c,z, we get them from an external oracle *)
      (w, c, z) <@ HE.get_trans(pk,sk);
      
      Rep_QRO.set((w,m),c);
      return (w,z);      
    }
}.

 (* This time we also have to change the game as the oracle needs the public key. 
    Game 3 is otherwise the EF_CMA_RO game with IDS_Sig.verify inlined. *)
 local module Game3(R: QRO_ri, A : Adv_EFCMA_RO) = {
    module O = Oracle3_CMA
    module A = A(R,O)

    proc main() : bool = {
      var pk: PK;
      var sk: SK;
      var m': M;
      var sig': Sig;
      var is_valid: bool;
      var is_fresh: bool;
      var w', c', z', nrqs;

      (pk, sk) <$ keygen;
      R.init();
      O.init(pk,sk);
      (m', sig') <@ A.forge(pk);
      (w', z') <- sig'; 
      c' <@ R.hc(w',m');
      is_valid <- verify pk w' c' z';
      is_fresh <@ O.fresh(m');
      nrqs <@ O.nr_queries();

      return is_valid /\ is_fresh /\ nrqs <= qs_bound; 
    }
  }.

(* This is simply a rewriting proof, nothing interesting *)
local lemma hop3 &m : 
  Pr [EF_CMA_RO(IDS_Sig(P, V), A, Rep_QRO, Oracle2_CMA).main() @ &m : res] =
  Pr [Game3(Rep_QRO, A).main() @ &m : res].
proof.
byequiv => //; proc; inline *; auto.
call (_: ={glob Rep_QRO} /\ ={BaseOracle.qs} /\ ={sk}(O_CMA_Default,Oracle3_CMA)).
  + proc. inline *. by auto.
  + proc. by auto. 
  auto => />. progress. by smt().
  auto => />. swap {2} 1 2. auto => />. progress. swap{2} 4 -1.  auto. by smt().
qed.


(* ----------------------------------------------------------------------*)
(*                          Fourth game hop:                             *)
(* Third modification of oracle:                                         *)
(* use HVZK Simulator in place of Honest_Execution to obtain transcript  *)
(* ----------------------------------------------------------------------*)

(* new oracle that uses Sim *)
local module (Oracle4_CMA (Sim : HVZK_Sim): SOracle_CMA)  = {
    include var BaseOracle
    var pk: PK

    proc init(pki: PK) : unit = {
      pk <- pki;
      qs <- [];
    }

    proc sign(m: M) : Sig = {
      var sig: Sig;

      var w,c,z;

      qs <- rcons qs m;

      (w, c, z) <@ Sim.get_trans(pk);
      
      Rep_QRO.set((w,m),c);

      return (w,z);      
    }
}.

 (* This is essentially the game from before, 
    we just do not give the sk to the oracle 
    and use Sim
  *)
 local module Game4(R: QRO_ri, A : Adv_EFCMA_RO, Sim : HVZK_Sim) = {
    module O = Oracle4_CMA(Sim)
    module A = A(R, O)

    proc main() : bool = {
      var pk: PK;
      var sk: SK;
      var m': M;
      var sig': Sig;
      var is_valid: bool;
      var is_fresh: bool;
      var w', c', z', nrqs;

      (pk, sk) <$ keygen;
      R.init();
      O.init(pk);

      (m', sig') <@ A.forge(pk);
      
      (w', z') <- sig'; 
      c' <@ R.hc(w',m');
      is_valid <- verify pk w' c' z';
      is_fresh <@ O.fresh(m');
      nrqs <@ O.nr_queries();

      return is_valid /\ is_fresh /\ nrqs <= qs_bound; 
    }
  }.


local lemma hop4 &m : 
  `|  Pr [Game3(Rep_QRO, A).main() @ &m : res] -
      Pr [Game4(Rep_QRO, A, Sim).main() @ &m : res]|
   =
   `|Pr [HVZK_Game (Sim, P, V, Red_HVZK(A)).main(qs_bound, false) @ &m : res] -
     Pr [HVZK_Game (Sim, P, V, Red_HVZK(A)).main(qs_bound, true) @ &m : res]|.
proof.
have -> : Pr [Game3(Rep_QRO, A).main() @ &m : res] 
           = Pr [HVZK_Game (Sim, P, V, Red_HVZK(A)).main(qs_bound, false) @ &m : res].  
byequiv => //. proc. rcondf {2} 2. auto. conseq />. auto.
inline *.
auto. call ( _ : ={glob Rep_QRO} /\  ={pk,sk}(Oracle3_CMA,HVZK_HE_Oracle) 
               /\ ={BaseOracle.qs}).
+ proc. inline *. wp. rnd. wp. rnd. by auto. 
+ proc. by auto.
+ wp. by auto => />.
have -> : Pr [Game4(Rep_QRO, A, Sim).main() @ &m : res] =
            Pr [HVZK_Game (Sim, P, V, Red_HVZK(A)).main(qs_bound, true) @ &m : res].
byequiv => //. proc. rcondt {2} 2. auto. conseq />. auto.
inline *.
auto. call ( _ : ={glob Rep_QRO, glob Sim} /\  ={pk}(Oracle4_CMA,HVZK_Sim_Oracle) 
               /\ ={BaseOracle.qs}).
+ proc. inline *. wp. call ( _ : true). by auto.
+ proc. by auto.
+ wp. by auto => />.
done.
qed.


(* The KOA_Forger succeeds if A succeeds *)

local lemma hop5 &m : 
  Pr [Game4(Rep_QRO, A, Sim).main() @ &m : res] <=
  Pr [EF_KOA_RO(IDS_Sig(P, V), KOA_Forger(A, Sim), QRO).main() @ &m : res].
proof.
  byequiv => //. proc. inline *. wp. simplify.
  seq 7 11 : (#pre /\ ={pk,sk} /\ ={BaseOracle.qs} /\ ={pk}(Oracle4_CMA,CMA_KOA_Red_Oracle)
        /\ Rep_QRO.f{1} = QRO.h{2} /\ ={prog_list, ch}(Rep_QRO, Wrapped_QRO)
        /\ BaseOracle.qs{1} = [] /\ Rep_QRO.prog_list{1} = [] 
        /\ Rep_QRO.ch{1} = 0 /\ pk{1} = pk1{2}).
  auto. swap {2} 3 -2. by auto.
  call ( : ={glob Sim} /\  ={BaseOracle.qs} /\ ={pk}(Oracle4_CMA,CMA_KOA_Red_Oracle)
        /\ Rep_QRO.f{1} = QRO.h{2} /\ ={prog_list, ch}(Rep_QRO, Wrapped_QRO)
        /\ forall w m c, (((w,m),c) \in Rep_QRO.prog_list{1}) => (m \in BaseOracle.qs{1}) 
).
+ proc. auto. inline {1} 3. inline {2} 3. auto. call ( _ : true ). auto => /> *. by smt(mem_rcons). 
+ proc. inline *. by auto. 
+ auto. move => />. move => &mem forgery querylist proglist consistant_lists vrytrue frgrynew sizeqrylst. 
+ have -> : (QRO.h{mem} (forgery.`2.`1, forgery.`1)) = (if assoc querylist (forgery.`2.`1, forgery.`1) = None then
              QRO.h{mem} (forgery.`2.`1, forgery.`1)
            else oget (assoc querylist (forgery.`2.`1, forgery.`1))); trivial. 
+ have -> : assoc querylist (forgery.`2.`1, forgery.`1) = None; trivial. by smt(assocP).
qed.

lemma main_result &m : 
  Pr [EF_CMA_RO(IDS_Sig(P, V), A, QRO, O_CMA_Default).main() @ &m : res]
    <=  Pr [EF_KOA_RO(IDS_Sig(P, V), KOA_Forger(A, Sim), QRO).main() @ &m : res] 
       +  `|Pr [HVZK_Game (Sim, P, V, Red_HVZK(A)).main(qs_bound, false) @ &m : res] -
             Pr [HVZK_Game (Sim, P, V, Red_HVZK(A)).main(qs_bound, true) @ &m : res]|
       +  (3%r/2%r) * rep_ctr%r * sqrt (query_ctr%r*p_max_bound).
proof.
smt(hop1 hop2 hop3 hop4 hop5).
qed.
end section.

(* NMA to Lossy using GSPB *)

require import HashFunctionBounds.
clone import BF with
   type X <- W*M,
   theory Reprogram.MUFF <- MUFF,
   type Y <- C,
   type Aux = PK.

module PL = {
   include P [-keygen]
   proc keygen() : PK * SK = {
        var pk;
        pk <@ L.keygen();
        return (pk,witness);
   }
}.

module EF_KOA_RO_pk(S : Scheme_RO, A : Adv_EFKOA_RO, O : QRO_i) = {
  proc main_pk(pk : PK): bool = {
    var sk : SK;
    var m : M;
    var sig : Sig;
    var is_valid : bool;
    
    O.init();
    (m, sig) <@ A(O).forge(pk);
    is_valid <@ S(O).verify(pk, m, sig);
    
    return is_valid;
  }

  proc main() = {
    var pk,sk,b;
    (pk, sk) <@ S(O).keygen();
    b <@ main_pk(pk);
    return b;
  }
}.


module Dist(S : Scheme_RO, A : Adv_EFKOA_RO, O : QRO_i) : PK_Distinguisher = {
   proc distinguish = EF_KOA_RO_pk(S,A,O).main_pk
}.

section.

declare qmodule A <: Adv_EFKOA_RO {-QRO}.


lemma hop1_lossypk &m : 
   `| Pr [ EF_KOA_RO(IDS_Sig(P, V), A, QRO).main() @ &m : res] - 
       Pr [ EF_KOA_RO(IDS_Sig(PL, V), A, QRO).main() @ &m : res] | =
     `| Pr[PK_Dist_Game (P, L, Dist(IDS_Sig(P, V),A,QRO)).main(true) @ &m : res] 
      - Pr[PK_Dist_Game (P, L, Dist(IDS_Sig(P, V),A,QRO)).main(false) @ &m : res] |. 
do 2!congr; try congr; byequiv => //;proc.
+ rcondt {2} 1; 1: by auto.
  by inline {1} 2; inline {1} 2; inline {2} 2; swap {2} 3 -2;sim.
rcondf {2} 1; 1: by auto.
by inline {1} 2; inline {1} 2; inline {1} 2;inline {2} 2; swap {2} 3 -2;sim;wp;conseq />;sim.
qed.

lemma koa_koa_pk &m :
   Pr [ EF_KOA_RO(IDS_Sig(PL, V), A, QRO).main() @ &m : res] =
   Pr [ EF_KOA_RO_pk(IDS_Sig(PL, V), A, QRO).main() @ &m : res]
  by byequiv => //;proc; inline {1} 2; inline {2} 2; swap {2} 3 -2;sim.

end section.

require import Dexcepted.

op (`\`) ['a] (d : 'a distr) (P : 'a -> bool) : 'a distr =
  if mu d P = 1%r then dunit witness
  else d \ P.
 
lemma dexcep_ll ['a] (d : 'a distr) (P : 'a -> bool) : 
   is_lossless d => is_lossless (d `\` P).
proof.
  rewrite /(`\`).
  case: (mu d P = 1%r);1:by move=> *; apply dunit_ll.
  move=> *; apply dexcepted_ll => //; smt(mu_bounded).
qed.

lemma dexcep1E  ['a] (d : 'a distr) (P : 'a -> bool) x :
  mu1 (d `\` P) x = 
   if mu d P = 1%r then b2r (witness = x)
   else if P x then 0%r else mu1 d x / (weight d - mu d P).
proof.
  by rewrite /(`\`); case (mu d P = 1%r) => _; rewrite ?dunit1E // dexcepted1E.
qed.

module (B(A : Adv_EFKOA_RO): GBFO_F) (BFO : BFO_t)  = {
   var pk : PK
   var goodChal : (W*M) -> C
   var badChal : (W*M) -> C

  module O = {
    proc hc(x : W*M) = {
      var b;      
      b <@ BFO.hq(x);
      return if b  then goodChal x else badChal x;
    }
    qproc hq(x : W*M) = {
      var b;      
      b <@ BFO.hq(x);
      return if b  then goodChal x else badChal x;
    }
  }   

   proc lambdas(_pk : PK) : (W*M -> real) = { 
      var _ps;
      
      pk <- _pk;
      _ps <- fun (wm : (W*M)) => mu dC (fun c => has (verify pk wm.`1 c) FinZ.enum);
      goodChal <$ MUFF.dfun (fun (wm : (W*M)) => dC `\` (fun c => ! (has (verify pk wm.`1 c) FinZ.enum)));
      badChal <$ MUFF.dfun (fun (wm : (W*M)) => dC `\` (fun c => has (verify pk wm.`1 c) FinZ.enum));
      return _ps;
   }
   proc find() : (W*M) = { 
      var frg;
      frg <@ A(O).forge(pk);
      return (frg.`2.`1, frg.`1);
   }
}.

section.

declare qmodule A <: Adv_EFKOA_RO {-QRO, -GBFO1, -B}.

local module Aux = {
   proc left() = {
     QRO.h <$ dfhash; 
   }
   proc right() = {
      B.goodChal <$ MUFF.dfun (fun (wm : (W*M)) => dC `\` (fun c => ! (has (verify B.pk wm.`1 c) FinZ.enum)));
      B.badChal <$ MUFF.dfun (fun (wm : (W*M)) => dC `\` (fun c => has (verify B.pk wm.`1 c) FinZ.enum));
      GBFO1.h <$ (MixLambdaDFun.DFBM.dfun_biased 
        (fun (wm : W * M) => mu dC (fun (c : C) => has ((verify B.pk wm.`1 c)) FinZ.enum)));
      QRO.h <- fun wm => if GBFO1.h wm then B.goodChal wm else B.badChal wm;
   }                 
}.                   
                     
local hoare aux1 _pk : 
   Aux.right : B.pk = _pk ==> 
      forall (result_R : M*Sig),
      (verify _pk result_R.`2.`1
       (if GBFO1.h (result_R.`2.`1, result_R.`1) then B.goodChal (result_R.`2.`1, result_R.`1)
        else B.badChal (result_R.`2.`1, result_R.`1)) result_R.`2.`2) =>
    GBFO1.h (result_R.`2.`1, result_R.`1).
proof.               
proc.                
auto => /> gC /MUFF.dfun_supp /= HgC bC /MUFF.dfun_supp /= HbC h /MUFF.dfun_supp /= Hh ms.
case (h (ms.`2.`1, ms.`1)) => // hm.
move: (HbC (ms.`2.`1,ms.`1)) (Hh (ms.`2.`1,ms.`1)) => /=.
rewrite /(`\`).      
case (mu dC (fun (c : C) => has (verify _pk ms.`2.`1 c) FinZ.enum) = 1%r).
+ by move=> ->; rewrite hm /support  Biased.dbiased1E /= /#.
move=> _ /supp_dexcepted /=; smt (hasP FinZ.enumP). 
qed.                 
                     
lemma funrepro (__pk : PK) :
(*  (forall w, mu dC (fun (c : C) => has (verify __pk w c) FinZ.enum) < 1%r) => 
  (forall w, mu dC (fun (c : C) => !has (verify __pk w c) FinZ.enum) < 1%r) =>  *)
  (dmap dfhash (fun (h : W * M -> C) => h)) =
  (dlet ((MUFF.dfun (fun (wm : W * M) => dC `\` fun (c : C) => ! (has (verify __pk wm.`1 c) FinZ.enum))))
        (fun (goodChal : W * M -> C) =>
           dlet ((MUFF.dfun (fun (wm : W * M) => dC `\` fun (c : C) => (has (verify __pk wm.`1 c) FinZ.enum))))
             (fun (badChal : W * M -> C) =>
                dmap 
                  ((MixLambdaDFun.DFBM.dfun_biased
                      (fun (wm : W * M) => mu dC (fun (c : C) => (has (verify __pk wm.`1 c) FinZ.enum)))))
                  (fun (h : W * M -> bool) (wm : W * M) => if h wm then goodChal wm else badChal wm)))).
proof.               
rewrite dmap_id /dfhash (*=> hverif hnverif *).
have -> :            
  (fun (goodChal : W * M -> C) =>
     dlet ((MUFF.dfun
             (fun (wm : W * M) =>
                dC `\` fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum)))
      (fun (badChal : W * M -> C) =>
        dmap ((MixLambdaDFun.DFBM.dfun_biased
                (fun (wm : W * M) =>
                   mu dC (fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum))))
         (fun (h : W * M -> bool) (wm : W * M) =>
           if h wm then goodChal wm else badChal wm)))
  =                  
   (fun (goodChal : W * M -> C) => 
     MUFF.dfun (fun (wm : W * M) => 
       dlet (dC `\` fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum) 
          (fun badChal : C =>
            dlet (DBool.Biased.dbiased (mu dC (fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum)))
              (fun (h : bool) => dunit (if h then goodChal wm else badChal))))).
+ apply fun_ext => goodChal.
  rewrite -MUFF.dlet_dfun; apply eq_dlet => // badChal.
  rewrite (MUFF.dmap_dfun _ (fun wm h => if h then goodChal wm else badChal wm)).
  by congr; apply fun_ext => wm.
rewrite (MUFF.dlet_dfun _ (fun (wm: W * M) (goodChal:C) => 
 dlet (dC `\` fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum)
             (fun (badChal : C) =>
                dlet 
                  ((Biased.dbiased
                      (mu dC
                         (fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum))))
                  (fun (h : bool) =>
                     dunit (if h then goodChal else badChal))))).
congr; apply fun_ext => wm /=.
have -> :            
  dlet (dC `\` fun (c : C) => ! has (verify __pk wm.`1 c) FinZ.enum)
  (fun (goodChal : C) =>
     dlet (dC `\` fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum)
       (fun (badChal : C) =>
          dlet       
            ((Biased.dbiased
                (mu dC (fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum))))
            (fun (h : bool) => dunit (if h then goodChal else badChal)))) = 
  dlet ((dC `\` fun (c : C) => ! has (verify __pk wm.`1 c) FinZ.enum) `*` 
        (dC `\` fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum)) 
       (fun p : _ * _ => 
          dlet (Biased.dbiased  (mu dC (fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum)))
            (fun h => dunit (if h then p.`1 else p.`2))).
+ rewrite dprod_dlet dlet_dlet; apply eq_dlet => //= goodChal.
  by rewrite dlet_dlet; apply eq_dlet => //= badChal; rewrite dlet_unit.
rewrite dlet_swap /= eq_distr => k.
rewrite dlet1E (RealSeries.sumE_fin _ [true; false]) 1:// 1:/#.
rewrite !StdBigop.Bigreal.BRA.big_cons /predT StdBigop.Bigreal.BRA.big_nil /=.
rewrite !Biased.dbiased1E /= !dlet_dunit.
rewrite !dmap1E /(\o) (dprodEl _ _ (pred1 k)) (dprodEr _ _ (pred1 k)).
rewrite Biased.clamp_id; 1: by apply mu_bounded.
rewrite !dexcep1E /= /dhash mu_not !dexcep_ll dC_ll.
case: (has (verify __pk wm.`1 k) FinZ.enum) => /= ?.
+ have ? : 0%r < mu dC (fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum).
  + by apply witness_support => /=; exists k; rewrite dC_fu.
  have -> /= : 1%r - mu dC (fun (x : hash) => has (verify __pk wm.`1 x) FinZ.enum) <> 1%r by smt().
  case: (mu dC (fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum) = 1%r) => [-> // | _ /=].
  field; smt().      
have heq : mu dC (fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum) <> 1%r.
+ have ? : 0%r < mu dC (fun (c : C) => !has (verify __pk wm.`1 c) FinZ.enum).
  + by apply witness_support => /=; exists k; rewrite dC_fu.
  by rewrite (mu_eq _ (fun (c : C) => has (verify __pk wm.`1 c) FinZ.enum)
                 (fun c => !!has (verify __pk wm.`1 c) FinZ.enum)) 1:// mu_not dC_ll /#.
rewrite heq /=.      
case: (mu dC (fun (x : hash) => has (verify __pk wm.`1 x) FinZ.enum) = 0%r) => [-> // | ? /=].
have -> /= : 1%r - mu dC (fun (x : hash) => has (verify __pk wm.`1 x) FinZ.enum) <> 1%r by smt().
field => /#.         
qed.                 
                     
local equiv aux2 :   
   Aux.right ~ Aux.left: true ==> ={QRO.h}.
proc.                
rnd :  *0 *0; auto => /> &2.
rewrite !(funrepro B.pk{2}) //=.
qed.                 
                     
local equiv aux _pk : 
   Aux.right ~ Aux.left : B.pk{1} = _pk ==> ={QRO.h} /\
  forall (result_R : M*Sig),
      (verify _pk result_R.`2.`1
       (if GBFO1.h{1} (result_R.`2.`1, result_R.`1) then B.goodChal{1} (result_R.`2.`1, result_R.`1)
        else B.badChal{1} (result_R.`2.`1, result_R.`1)) result_R.`2.`2) =>
    GBFO1.h{1} (result_R.`2.`1, result_R.`1) by conseq aux2 (aux1 _pk) => //.
                     
lemma reduction __pk lambda &m : 
   lambda = max_prob dC
                 (fun (w : W) (c : C) => has (verify __pk w c) FinZ.enum) FinW.enum =>
  Pr [ GBFO_Find(B(A)).main(lambda,__pk) @ &m : res] >=
   Pr [ EF_KOA_RO_pk(IDS_Sig(PL, V), A, QRO).main_pk(__pk) @ &m : res].
proof.               
move => ->.          
byequiv => //=;symmetry.
proc;rcondt {1} 3.   
+ move => &hr; inline *;auto => /> _ _ _ _ wm; split; 1: by smt(mu_bounded).
  move => _;rewrite /max_prob /max_pw /=.
  move : (FinW.enumP wm.`1).
  rewrite -(mem_head_behead witness FinW.enum); 1: by smt(in_nil FinW.enumP).
  elim (behead FinW.enum) => /=; 1: by move => -> //. 
  move => w ws H H0. 
  case (wm.`1 = w) => [<<- /#| ?].
  move => *;move : (H _); 1: by smt().
  move => H1.        
  case ((foldr       
       (fun (w0 : W) (prevm : real * W) =>
          if prevm.`1 < mu dC (fun (c : C) => has ((verify pk{hr} w0 c)) FinZ.enum) then
            (mu dC (fun (c : C) => has ((verify pk{hr} w0 c)) FinZ.enum), w0)
          else prevm)
       (mu dC (fun (c : C) => has ((verify pk{hr} (head witness FinW.enum) c)) FinZ.enum), head witness FinW.enum)
       ws).`1 <      
    mu dC (fun (c : C) => has ((verify pk{hr} w c)) FinZ.enum)).
  + by move : H1; pose xx := (foldr
   (fun (w0 : W) (prevm : real * W) =>
      if prevm.`1 < mu dC (fun (c : C) => has (verify pk{hr} w0 c) FinZ.enum) then
        (mu dC (fun (c : C) => has (verify pk{hr} w0 c) FinZ.enum), w0)
      else prevm)    
   (mu dC (fun (c : C) => has (verify pk{hr} (head witness FinW.enum) c) FinZ.enum), head witness FinW.enum) ws); smt().
  by move => *; apply H1.
                     
inline {2} 3;inline {2} 7; inline {2}  10; inline {1} 4;wp; conseq />.
call(_:QRO.h{2} = fun x0 => if GBFO1.h{1} x0 then B.goodChal{1} x0 else B.badChal{1} x0).
by proc;inline *; auto => />.               
by proc;inline *;auto => />.
                     
inline *; conseq (_: _ ==> 
   pk{2} = __pk /\ B.pk{1} = __pk /\ aux{1} = __pk /\
   (QRO.h{2} = fun (x0 : W * M) => if GBFO1.h{1} x0 then B.goodChal{1} x0 else B.badChal{1} x0) /\
  forall (result_R : M * Sig),
    (verify __pk result_R.`2.`1
       (if GBFO1.h{1} (result_R.`2.`1, result_R.`1) then B.goodChal{1} (result_R.`2.`1, result_R.`1)
        else B.badChal{1} (result_R.`2.`1, result_R.`1)) result_R.`2.`2) =>
    GBFO1.h{1} (result_R.`2.`1, result_R.`1)); 1: by smt().
sp 3 1;conseq />.    
transitivity {1} { Aux.right(); } 
        (B.pk{1} = __pk /\ B.pk{2} = __pk /\ aux{1} = __pk ==> 
          QRO.h{2} = (fun (x0 : W * M) => if GBFO1.h{1} x0 then B.goodChal{1} x0 else B.badChal{1} x0) /\
  forall (result_R : M * Sig),
    (verify aux{1} result_R.`2.`1
       (if GBFO1.h{1} (result_R.`2.`1, result_R.`1) then B.goodChal{1} (result_R.`2.`1, result_R.`1)
        else B.badChal{1} (result_R.`2.`1, result_R.`1)) result_R.`2.`2) =>
    GBFO1.h{1} (result_R.`2.`1, result_R.`1))
       (B.pk{1} = __pk ==> ={QRO.h} /\ 
            forall (result_R : M * Sig),
              (verify __pk result_R.`2.`1
                 (if GBFO1.h{1} (result_R.`2.`1, result_R.`1) then
                    B.goodChal{1} (result_R.`2.`1, result_R.`1)
                  else B.badChal{1} (result_R.`2.`1, result_R.`1))
                 result_R.`2.`2) =>
              GBFO1.h{1} (result_R.`2.`1, result_R.`1)); 1,2: smt().
+ inline {2} 1; auto => /> => gC HgC bC HbC h /MUFF.dfun_supp /= Hh ms.
  rewrite MUFF.dfun_supp /= in HbC; move : (Hh (ms.`2.`1,ms.`1)) (HbC (ms.`2.`1,ms.`1)).
  rewrite /(`\`).    
  case (mu dC (fun (c : C) => has (verify __pk ms.`2.`1 c) FinZ.enum) = 1%r).
  + by move=> ->; rewrite /support  Biased.dbiased1E /= /#.
  move=> -> /= _ /supp_dexcepted /=; smt (hasP FinZ.enumP). 
                     
transitivity {2} { Aux.left(); } 
                 (B.pk{1} = __pk ==>
                 ={QRO.h} /\
  forall (result_R : M * Sig),
    (verify __pk result_R.`2.`1
       (if GBFO1.h{1} (result_R.`2.`1, result_R.`1) then B.goodChal{1} (result_R.`2.`1, result_R.`1)
        else B.badChal{1} (result_R.`2.`1, result_R.`1)) result_R.`2.`2) =>
    GBFO1.h{1} (result_R.`2.`1, result_R.`1))
                 (true ==> ={QRO.h}); 1,2:smt().
+ by call (aux __pk) => />//.
by inline *;sim.     
qed.                 
                     
end section.         
                     
(* Type of adversary *)
op cbfoAF : int.     
op qbfoF : int.      
                     
axiom qF_ge0 : 0 <= qbfoF. 
                     
require import RealSeries.
require import StdBigop. 
require QMeans.      
import Bigreal.      
import BRA.          
import Finite.       
                     
clone import QMeans with
   type input <- PK, 
   type output <- bool,
   op d <- lossy_kg. 
                     
section.             
                     
require import Xint. 
declare qmodule A <: Adv_EFKOA_RO(* [ forge : `{N cbfoAF, #O.h : qbfoF} ]*) {-QRO, -GBFO1, -B} .
                     
declare op cbfoBF : int.
declare axiom cF_ge0 : 0 <= cbfoBF.
lemma sq_ge0_8 (x : real) : 0%r <= 8%r * x ^ 2 by smt(expr2).

lemma reduction_bound __pk _lambda &m :
   _lambda = max_prob dC
                 (fun (w : W) (c : C) => has (verify __pk w c) FinZ.enum) FinW.enum =>
   Pr [ EF_KOA_RO_pk(IDS_Sig(PL, V), A, QRO).main_pk(__pk) @ &m : res] <=
       8%r*_lambda*(qbfoF+ 1)%r^2.
                     
move => lval; move : (reduction A __pk _lambda &m lval).
case (0%r < _lambda < 1%r); last first.
+ move => lbound H.  
  case (_lambda = 0%r). 
  + move => l0; have : Pr[GBFO_Find(B(A)).main(_lambda, __pk) @ &m : res] = 0%r; last by smt(). 
    byphoare (_: lambda{hr} = 0%r ==> _) => //; hoare => /=; proc; inline *.
    seq 7 : (!r{hr} /\ lambda{hr} = 0%r);  1: by auto.
    if; last by auto.
    wp; call(_: true); 1, 2: by auto.
    auto => /> &hr nr H0 h indfun [m [w z]] /=. 
    have H1 : forall x, ps{hr} x = 0%r by smt().
    move : indfun; rewrite /dfun_biased MUFF.dfun_supp /= => indfun. 
    move : (indfun (w,m)).
    rewrite /support /dbiased muK; 1: by apply  DBool.Biased.isdistr_mbiased. 
    by smt().        
  + move => l1.      
    have  : 1%r <= 8%r * _lambda * (qbfoF + 1)%r ^ 2; last by smt( mu_bounded). 
    have : 1%r <= _lambda.
    + have hne : FinW.enum <> [] by move: (FinW.enumP witness); smt(in_nil).
      have hb := max_prob_bounded dC (fun (w : W) (c : C) => has (verify __pk w c) FinZ.enum) FinW.enum hne.
      smt().
    rewrite StdOrder.RealOrder.Domain.expr2 /=.
    by smt(qF_ge0 cF_ge0). 
move => lbound; move : (GFBO_bound (qbfoF+1) _ _lambda &m __pk (B(A)) lbound) => //. by smt(qF_ge0).
by smt().            
qed.                 
                     
local module W : Worker = {
   proc work = EF_KOA_RO_pk(IDS_Sig(PL, V), A, QRO).main_pk
}.                   
                     
lemma efkoaropk_expected &m : 
    Pr [ EF_KOA_RO(IDS_Sig(PL, V), A, QRO).main() @ &m : res] =
       big predT (fun (__pk: PK) => (mu1 lossy_kg __pk) * 
           Pr [EF_KOA_RO_pk(IDS_Sig(PL, V), A, QRO).main_pk(__pk) @ &m : res]) (to_seq (support lossy_kg)).
have -> :  Pr [ EF_KOA_RO(IDS_Sig(PL, V), A, QRO).main() @ &m : res] =
            Pr [ EF_KOA_RO_pk(IDS_Sig(PL, V), A, QRO).main() @ &m : res] by
 byequiv => //;proc => /=; inline *; swap {1} 3 -2;  sim; auto => />. 
have := Mean W &m (fun _ _ b => b) _ => /=. 
+ apply finiteP; exists (filter (fun pk => pk \in lossy_kg) FinPK.enum).
  by move => x Hx; rewrite mem_filter /= Hx /= FinPK.enumP.
move => <-.          
byequiv (_: ={glob A} ==> res{2}.`2 = res{1}) => //.
proc => /=; inline *; sim; auto => />.
qed.                 
                     
lemma efkoaro_bound &m : 
    Pr [ EF_KOA_RO(IDS_Sig(PL, V), A, QRO).main() @ &m : res] <=
       big predT (fun (__pk: PK) => 
         let lambda = max_prob dC
                 (fun (w : W) (c : C) => has (verify __pk w c) FinZ.enum) FinW.enum in
         (mu1 lossy_kg __pk) * 8%r*lambda*(qbfoF+1)%r^2) (to_seq (support lossy_kg)).
have : big predT (fun (__pk: PK) => (mu1 lossy_kg __pk) * 
           Pr [EF_KOA_RO_pk(IDS_Sig(PL, V), A, QRO).main_pk(__pk) @ &m : res]) (to_seq (support lossy_kg)) <= 
       big predT (fun (__pk: PK) => 
         let lambda = max_prob dC
                 (fun (w : W) (c : C) => has (verify __pk w c) FinZ.enum) FinW.enum in
         (mu1 lossy_kg __pk) * 8%r*lambda*(qbfoF+1)%r^2) (to_seq (support lossy_kg)).
+ apply ler_sum => pk _ /=. 
  rewrite -RField.mulrA -RField.mulrA.
  apply StdOrder.RealOrder.ler_wpmul2l; 1: by smt(mu_bounded).
  have := reduction_bound pk (max_prob dC (fun (w : W) (c : C) => has ((verify pk w c)) FinZ.enum) FinW.enum) &m => /=.
  by smt().          
                     
rewrite -(efkoaropk_expected &m).
done.                
qed.                 
                     
lemma main_theorem &m : 
    Pr [ EF_KOA_RO(IDS_Sig(P, V), A, QRO).main() @ &m : res] <=
     `| Pr[PK_Dist_Game (P, L, Dist(IDS_Sig(P, V),A,QRO)).main(true) @ &m : res] 
      - Pr[PK_Dist_Game (P, L, Dist(IDS_Sig(P, V),A,QRO)).main(false) @ &m : res] | +
        (8%r*(qbfoF+1)%r^2)*Pr[ LossyImp_Game (L,V,C).main() @ &m : res ].
rewrite -(hop1_lossypk A).
rewrite (InfThImpersonation &m) mulr_sumr /=.
move : (efkoaro_bound &m). 
have -> : (fun (__pk : PK) =>
     let lambda = max_prob dC (fun (w : W) (c : C) => has (verify __pk w c) FinZ.enum) FinW.enum in
     mu1 lossy_kg __pk * 8%r * lambda * (qbfoF + 1)%r ^ 2) =
     (fun (i : PK) =>
     8%r * (qbfoF + 1)%r ^ 2 *
     (mu1 lossy_kg i * max_prob dC (fun (w : W) (c : C) => has (verify i w c) FinZ.enum) FinW.enum)).
by apply fun_ext => pk /=;ring.
pose x := (fun (i : PK) =>
     8%r * (qbfoF + 1)%r ^ 2 *
     (mu1 lossy_kg i * max_prob dC (fun (w : W) (c : C) => has (verify i w c) FinZ.enum) FinW.enum)).
                     
have H : big predT x (to_seq (support lossy_kg)) <=
         big predT x FinPK.enum; last by smt().
                     
have <- : big predT x ((filter (fun pk => pk \in lossy_kg) FinPK.enum) ++ 
    (filter (predC (fun pk => pk \in lossy_kg)) FinPK.enum)) = big predT x FinPK.enum 
        by apply eq_big_perm; apply perm_filterC. 
                     
rewrite big_cat.     
                     
have H : perm_eq (filter (fun (pk : PK) => pk \in lossy_kg) FinPK.enum) 
           (to_seq (support lossy_kg)); last first.
                     
+ rewrite (eq_big_perm _ _ _ _ H).          
  have : 0%r <= big predT x (filter (predC (fun (pk : PK) => pk \in lossy_kg)) FinPK.enum); last by smt().
  rewrite /predC /= /x; apply sumr_ge0 => pk * /=. 
  have H0 : 0%r <= 8%r * (qbfoF + 1)%r ^ 2 by apply sq_ge0_8.
  have H1 : 0%r <= mu1 lossy_kg pk by smt(mu_bounded).
  have H2 : 0%r <= max_prob dC (fun (w : W) (c : C) => has (verify pk w c) FinZ.enum) FinW.enum.
  + have hne : FinW.enum <> [] by move: (FinW.enumP witness); smt(in_nil).
    have hb := max_prob_bounded dC (fun (w : W) (c : C) => has (verify pk w c) FinZ.enum) FinW.enum hne.
    smt().
  by apply (mulr_ge0 _ _ H0); apply (mulr_ge0 _ _ H1 H2).
                     
apply uniq_perm_eq;1: by apply filter_uniq; apply FinPK.enum_uniq.
+ apply   uniq_to_seq;apply finiteP; exists (filter (fun pk => pk \in lossy_kg) FinPK.enum).
                     
move => pk. rewrite mem_filter /= FinPK.enumP /= mem_to_seq //=.
apply finiteP; exists (filter (fun pk => pk \in lossy_kg) FinPK.enum).
by move => ppk Hppk; rewrite mem_filter /= Hppk /= FinPK.enumP.
qed.                 
                     
end section.         
end T1.              
