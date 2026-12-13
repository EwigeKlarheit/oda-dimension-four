import J68

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
namespace Combo
variable {P : Pad} {u s : ℤ} (C : S.Combo z i j t r u s P)
include C

theorem new_ray (a : S.Corner i j)
    (ha : P.longSide (mirror z ∘ S.slot i j u) (mirror z (S.slot i j u (a,true)))) :
    S.bandFee i a.val.1 a.val.2 u=1 ∧
      bump S i a.val.1 u=0 ∧ bump S i a.val.2 u=0 := by
  obtain ⟨v,M⟩ := a.2
  obtain ⟨x,hx,y,hy,hn,h₁,h₂⟩ := C.rim _ ha
  rw [slot_sum_int,sub_eq_zero] at h₁ h₂
  have a₁ := bump_small hx.1 hx.2.1 a.val.1
  have a₂ := bump_small hx.1 hx.2.1 a.val.2
  have b₁ := bump_small hy.1 hy.2.1 a.val.1
  have b₂ := bump_small hy.1 hy.2.1 a.val.2
  have := bump_bound (S:=S) (t:=u) i a.val.1
  have := bump_bound (S:=S) (t:=u) i a.val.2
  have := S.fee_bound i a.val.1 a.val.2 u
  have he : S.sl a.val.1 x ≠ S.sl a.val.1 y := fun he =>
    hn (M.eq (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm) he (by omega))
  omega

theorem new_two (ht : t=u) (a : S.Corner i j)
    (ha : P.longSide (mirror z ∘ S.slot i j u) (mirror z (S.slot i j u (a,true)))) :
    S.bothUnits i j t r a.val.1 a.val.2 := by
  obtain ⟨v,M⟩ := a.2
  obtain ⟨hf,h₁,h₂⟩ := C.new_ray a ha
  rw [← ht] at hf h₁ h₂
  obtain ⟨x,hx,hx₁,hx₂⟩ := C.N.terrace.rich _ _ _ M
  obtain ⟨y,hy,hy₁,hy₂⟩ := C.N.terrace.rich _ _ _ M.swap
  rw [S.fee_sym] at hy₂
  exact ⟨⟨y,hy,by omega,by omega⟩,⟨x,hx,by omega,by omega⟩⟩

end Combo

end Oda.Concrete.Smooth

