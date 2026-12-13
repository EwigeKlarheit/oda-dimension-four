import L17

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

def Tall (S:Smooth V I) (i:I) := ∃ w:V, 2≤S.level i w
namespace Extremes
variable (E:S.Extremes i p v w)
include E

omit E [Fintype I] in
theorem motion :
    S.speed v p i + S.speed w (-p) i =
      p v-p w-(p (S.firstSite v i)-p (S.firstSite w i)) := by
  simp only [speed,firstSite,map_add,AddMonoidHom.neg_apply];ring

theorem total (R:S.Outside z i) (hp:S.ActiveRow i p) :
    6 ≤ (p v-p w)+(p (S.firstSite v i)-p (S.firstSite w i)) := by
  linarith only [(E.upper R hp).1,(E.lower R hp).1]

theorem slope (hx:Site V 1 x) :
    (p v-p w-(p (S.firstSite v i)-p (S.firstSite w i))) * S.sl i x ≤ p v-p w := by
  rw [← motion]
  have h:=E.flip.side hx
  simp only [AddMonoidHom.neg_apply] at h
  linarith only [h,E.side hx]

theorem reach (ht:S.Tall i) :
    p v-p w ≤ 2*(p (S.firstSite v i)-p (S.firstSite w i)) := by
  obtain ⟨u,hu⟩:=ht
  have h:=E.slope (x:=u.val) (one_site.mpr (vertex u))
  by_contra! h'
  have hh : 0≤p v-p w:=by
    have H:=E.side (x:=w.val) (one_site.mpr (vertex w))
    rwa [show S.sl i w.val=0 from E.right,mul_zero] at H
  have he : 0 ≤ p v-p w-(p (S.firstSite v i)-p (S.firstSite w i)):=by omega
  have := mul_le_mul_of_nonneg_left (show 2≤S.sl i u.val from hu) he
  linarith

end Extremes

end Oda.Concrete.Smooth

