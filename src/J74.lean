import J73

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
namespace Terrace
variable (N : S.Terrace i j t r)
include N

theorem singleton (M : S.Board v i j h k) (hn : ¬ S.edgeAt i j t r h (bump S i h t))
    {p q : R4} (hp : S.faceReal i j t r p) (hq : S.faceReal i j t r q)
    (hh : (bank S h).r p = bump S i h t) (hh' : (bank S h).r q = bump S i h t) : p=q := by
  let a : S.Corner i j := ⟨(h,k),v,M⟩
  let R := S.slot i j t (a,false)
  have weak (x) (hx : x ∈ S.plank i j t r) : 0 ≤ R.s x := slot_bound hx.1 hx.2.1 _
  have tight (p : R4) (he : (bank S h).r p = bump S i h t) : R.r p=0 := by
    unfold R;rw [slot_h];exact sub_eq_zero.mpr he
  have le (f : R4 →ₗ[ℝ] ℝ) : f p ≤ f q := by
    obtain ⟨x,hx,he,h₁⟩ := N.side hp weak (tight p hh) f
    obtain ⟨y,hy,he',h₂⟩ := N.side hq weak (tight q hh') (-f)
    unfold R at he he'
    rw [slot_h_int,sub_eq_zero] at he he'
    have hxy : x=y := by
      by_contra hne; exact hn ⟨x,hx,y,hy,hne,he,he'⟩
    rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_le_neg_iff,← hxy] at h₂
    exact h₁.trans h₂
  funext d
  have h₁ := le (LinearMap.proj d)
  have h₂ := le (-LinearMap.proj d)
  rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_le_neg_iff] at h₂
  exact le_antisymm h₁ h₂

end Terrace

end Oda.Concrete.Smooth

