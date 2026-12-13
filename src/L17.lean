import L16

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

namespace Board
variable (M : S.Board v i j h k)
include M

theorem bank_slope (ht:∀j,j≠i→0≤S.speed v p j) (hx:Site V 1 x) :
    S.speed v p i*S.sl i x ≤ p v-p x := by
  have H:=(S.sl_iff _).mp hx
  rw [M.loss]
  linarith only [mul_nonneg (ht j M.ij.symm) (H j),mul_nonneg (ht h M.ih.symm) (H h),
    mul_nonneg (ht k M.ik.symm) (H k)]

end Board

structure Extremes (S:Smooth V I) (i:I) (p:L4 →+ ℤ) (v w:V) : Prop where
  left : S.level i v=0
  right : S.level i w=0
  high : ∀j,j≠i→0≤S.speed v p j
  low : ∀j,j≠i→0≤S.speed w (-p) j

theorem extremes (S:Smooth V I) (i:I) (p:L4 →+ ℤ) : ∃ (v w:V),S.Extremes i p v w := by
  obtain ⟨v,hv,hp⟩:=S.base_top i p
  obtain ⟨w,hw,hm⟩:=S.base_top i (-p)
  exact ⟨v,w,hv,hw,hp,hm⟩

namespace Extremes
variable (E:S.Extremes i p v w)
include E

omit [Fintype I] in
theorem flip : S.Extremes i (-p) w v := ⟨E.right,E.left,E.low,by rw [neg_neg];exact E.high⟩

theorem side (hx:Site V 1 x) : S.speed v p i*S.sl i x ≤ p v-p x := by
  obtain ⟨j,h,k,M⟩:=single_board E.left
  exact M.bank_slope E.high hx

theorem upper (R:S.Outside z i) (hp:S.ActiveRow i p) :
    3≤p v + p (S.firstSite v i) - p z ∧
    (p v + p (S.firstSite v i) - p z ≤3 → ∃l,S.Flank i l ∧
      ∀x:L4,p v-p x=S.speed v p i*S.sl i x + S.sl l x) := by
  obtain ⟨j,h,k,M⟩:=single_board E.left
  exact M.mixed_price R hp E.high

theorem lower (R:S.Outside z i) (hp:S.ActiveRow i p) :
    3≤p z - p w - p (S.firstSite w i) ∧
    (p z - p w - p (S.firstSite w i) ≤3 → ∃l,S.Flank i l ∧
      ∀x:L4,p x-p w=S.speed w (-p) i*S.sl i x + S.sl l x) := by
  have H:=E.flip.upper R hp.neg
  simp only [AddMonoidHom.neg_apply] at H
  rw [show p z-p w-p (S.firstSite w i) = -p w + -p (S.firstSite w i) - -p z by ring]
  exact ⟨H.1,fun he=>by
    obtain ⟨l,hl,h⟩:=H.2 he
    exact ⟨l,hl,fun x=>by rw [← h];ring⟩⟩

end Extremes

end Oda.Concrete.Smooth

