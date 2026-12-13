import M132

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

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}

variable {w:V} {q:I} {b e:ℤ}

namespace Shelter
variable (C:S.Shelter v w i j h k q n a b e)
include C


theorem between_poles (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c)
    (hx:x∈S.plank i j 1 0) (U:Tone) :
    U (S.firstSite v i)≤U x ∧ U x≤U (S.firstSite w i) ∨
    U (S.firstSite w i)≤U x ∧ U x≤U (S.firstSite v i):=by
  have hk:S.sl k x=0:=(Y.ray hx).2.trans_eq (zero_mul _) |>.antisymm ((S.sl_iff _).mp hx.1 _)
  have ha:0≤(S.sl h x:ℝ):=Int.cast_nonneg ((S.sl_iff _).mp hx.1 _)
  have hb:(S.sl h x:ℝ)≤((n+a:ℤ):ℝ):=Int.cast_le.mpr (C.cap hx hk)
  have he:=congrArg U (Y.straight hx)
  rw[map_add,map_zsmul,zsmul_eq_mul] at he
  rw[C.pole.1,map_add,map_zsmul,zsmul_eq_mul]
  rcases le_total 0 (U (S.step v h)) with h₁|h₁
  · left;constructor <;>linarith only [he,mul_nonneg ha h₁,mul_le_mul_of_nonneg_right hb h₁]
  right;constructor <;>linarith only [he,mul_nonpos_of_nonneg_of_nonpos ha h₁,mul_le_mul_of_nonpos_right hb h₁]

theorem poles (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c) (K:Rise (S.plank i j 1 0) U s):
    Toggles U s (S.firstSite v i) (S.firstSite w i):=by
  obtain ⟨x,hx,hu⟩:=K.bot
  obtain ⟨y,hy,hv⟩:=K.top
  intro h
  have hh:U (S.firstSite v i)≤s:=by
    rcases C.between_poles Y hx U with he|he
    · exact he.1.trans hu
    exact h.mpr (he.1.trans hu)
  rcases C.between_poles Y hy U with he|he
  · exact hv.not_ge (he.2.trans (h.mp hh))
  exact hv.not_ge (he.2.trans hh)

end Shelter

end Oda.Concrete.Smooth

