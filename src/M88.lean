import M87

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

def crown (A:Set L4) (Q:Tone) := {x | Summit A Q x}

namespace Roof
variable (M:S.Roof v i j h k Q)
include M

theorem incline (ht:t=0 ∨ t=1) (hx:Turns (S.deck i t) U r Q)
    (O:Orders (crown (S.deck i t) Q) U r F) (hh:Q (S.step v h)<0):
    0<U (S.step v k)*F (S.step v k):=by
  obtain ⟨⟨x,hx,ha⟩,y,hy,hb⟩:=hx
  have hf:=O x ⟨hx,ha⟩ y ⟨hy,hb⟩
  have hu:=hb.trans_lt ha
  rw [M.line ht hx hh U,M.line ht hy hh U] at hu
  rw [M.line ht hx hh F,M.line ht hy hh F] at hf
  have h₁:0<((S.sl k x:ℝ)-S.sl k y)*U (S.step v k):=by linarith only [hu]
  have h₂:0<((S.sl k x:ℝ)-S.sl k y)*F (S.step v k):=by linarith only [hf]
  by_contra! he
  have h₃:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((S.sl k x:ℝ)-S.sl k y)) he
  linarith only [h₃,mul_pos h₁ h₂]

theorem angle (hx:Turns (S.deck i 0) U r Q) (hy:Turns (S.deck i 1) U s Q)
    (A:Orders (crown (S.deck i 0) Q) U r F) (E:Orders (crown (S.deck i 1) Q) U s (-F)) :
    Q (S.step v h)=0:=by
  refine M.flat.eq_of_not_lt ?_
  intro hh
  have ha:=M.incline (.inl rfl) hx A hh
  have he:=M.incline (.inr rfl) hy E hh
  rw [AddMonoidHom.neg_apply] at he
  linarith only [ha,he]

end Roof

end Oda.Concrete.Smooth

