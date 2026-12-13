import M105

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}

def wideTone (Q:Tone):R4 →ₗ[ℝ] ℝ := Oda.Concrete.gram (fun i=>Q (Oda.Concrete.unit i))

theorem wideTone_at (Q:Tone) (x:L4):wideTone Q (embed x)=Q x:=by
  change (∑ i,Q (Oda.Concrete.unit i) * (x i:ℝ))=Q x
  conv_rhs=>rw[Oda.Concrete.decompose x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,zsmul_eq_mul,mul_comm]

structure Crest (S:Smooth V I) (v:V) (i j h k:I) (Q:Tone) : Prop extends S.Board v i j h k where
  down : Q (S.step v h)<0
  flat : Q (S.step v k)≤0

theorem Flank.crest (M:S.Flank i j) (hn:∃d,S.Walk i j d ∧ Q d≠0):
    ∃v:V,∃h k,S.Crest v i j h k Q:=by
  obtain ⟨hne,u,hi,hj⟩:=M
  obtain ⟨_,_,M⟩:=board_of hne hi hj
  obtain ⟨v,h,k,N,ha,hb⟩:=M.summit (wideTone Q)
  rw[wideTone_at] at ha hb
  rcases ha.lt_or_eq with hh|hh
  · exact ⟨_,_,_,N,hh,hb⟩
  rcases hb.lt_or_eq with hk|hk
  · exact ⟨_,_,_,N.swap,hk,ha⟩
  obtain ⟨d,hd,he⟩:=hn
  exact (he (by rw [N.duo_pitch hd Q,hh,hk];ring)).elim

end Oda.Concrete.Smooth

