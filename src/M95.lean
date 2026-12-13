import M94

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

def Tube (A:Set L4) (U:Tone) (p q f:L4):=
  ∀z∈A,U q≤U z→U z≤U p→Stride A z f

theorem Tube.neg (H:Tube A U p q (-f)):Tube A U p q f:=
  fun z hz ha hb=>by simpa using (H z hz ha hb).neg

def BothTubes (A:Set L4) (U F:Tone) (p q f g:L4) :=
  Tube A U p q f ∨ Tube A (-F) q p g

namespace Board
variable (M:S.Board v i j h k)
include M

theorem parallel_tubes (hp:p∈S.plank i j t m) (hp':p+f∈S.plank i j t m)
    (hq:q∈S.plank i j t m) (hq':q+g∈S.plank i j t m)
    (h₁:U f=0) (h₂:F g=0) (h₃:U g=0) (h₄:F f=0)
    (hu:U q<U p) (hv:F q<F p) (he:0<G f) (hh:0<G g):
    BothTubes (S.plank i j t m) U F p q f g:=by
  rcases le_total (G f) (G g) with h|h
  · left
    exact fun _ hz hz₁ hz₂=>M.pick_stride hp hp' hq hq' h₁ h₃.le hu he
      (by rw[h₃,neg_zero,mul_zero];exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le) (sub_nonpos.mpr h)) hz hz₁ hz₂
  right
  have he':(-F) p<(-F) q:=by simpa using hv
  have h₄':(-F) f=0:=by simp[h₄]
  exact fun _ hz hz₁ hz₂=>M.pick_stride hq hq' hp hp' (by simp[h₂]) h₄'.le he' hh
    (by rw[h₄',neg_zero,mul_zero];exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he'.le) (sub_nonpos.mpr h)) hz hz₁ hz₂

end Board

end Oda.Concrete.Smooth

