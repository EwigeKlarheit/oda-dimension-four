import M226

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}

def Pane.reversal (P:Pane X n t) : Pane X n t:=P.opp.swap
theorem Pane.rev_e (P:Pane X n t) : P.reversal.e= -P.e:=by
  change X P.c-X P.d= -P.e;rw[P.d_eq,Pane.f];abel
theorem Pane.rev_f (P:Pane X n t) : P.reversal.f= -P.f:=by
  change X P.b-X P.d= -P.f;rw[P.d_eq,Pane.e];abel
theorem Pane.rev_a (P:Pane X n t) : X P.reversal.a= X P.a+P.e+P.f:=P.d_eq
theorem Pane.Duo.rev (h:P.Duo B ξ) : P.reversal.Duo B (!ξ):=by
  exact ⟨by rw[Bool.not_not];exact h.2.2.2,by rw[Bool.not_not];exact h.2.2.1,h.2.1,h.1⟩

def twirl (n:L4→+ℤ) (h:L4) (p:L4→+ℤ): L4→+ℤ:=
  -p+p h • n
theorem twirl_at (n:L4→+ℤ) (h:L4) (p:L4→+ℤ) (x:L4):twirl n h p x= -p x+p h*n x:=by
  simp[twirl]
theorem twirl_at' (n:L4→+ℤ) (h:L4) (p:L4→+ℤ) (x:L4) (e:n x=0):
    twirl n h p (-x)=p x:=by rw[twirl_at,map_neg,map_neg,e];ring

omit [Fintype I] in
theorem Triad.twirl {e f g j:L4} (D:S.Triad i n e f g u q)
    (hi:S.row i j=0) (hn:n j=1):
    S.Triad i n (-e) (-f) j (twirl n j u) (twirl n j q):=by
  refine ⟨by simp[D.re],by simp[D.rf],hi,by simp[D.ne],by simp[D.nf],hn,
    (twirl_at' _ _ _ _ D.ne).trans D.ue,(twirl_at' _ _ _ _ D.nf).trans D.uf,
    by simp[twirl_at,hn],(twirl_at' _ _ _ _ D.ne).trans D.we,(twirl_at' _ _ _ _ D.nf).trans D.wf,
    by simp[twirl_at,hn],?_⟩
  intro x hx
  have h:=D.expand _ hi
  rw[hn,one_smul] at h
  rw[twirl_at,twirl_at,smul_neg,smul_neg,add_smul,add_smul,neg_smul,neg_smul,
    show n x • j=n x • (u j • e+q j • f+g) from congrArg (n x • ·) h,
    smul_add,smul_add,←mul_smul,←mul_smul,mul_comm (n x),mul_comm (n x)]
  exact (D.expand _ hx).trans (by abel)

end Oda.Concrete.Smooth

