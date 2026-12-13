import K81

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

/-- A side of the common base of two heights. -/
def brim (S : Smooth V I) (i j g : I) := g≠i ∧ g≠j ∧
    ∃ v:V,S.level i v=0 ∧ S.level j v=0 ∧ S.level g v=0

omit [Fintype I] in
theorem brim.swap (h : S.brim i j g) : S.brim j i g := by
  obtain ⟨a,b,v,c,d,e⟩ := h;exact ⟨b,a,v,d,c,e⟩

theorem base_low (hm : S.meet i j) (hi : S.sl i x=1) (hj : S.sl j x=0)
    (ha : ∀ g,S.brim i j g → 0≤S.sl g x) : Site V 1 x := by
  obtain ⟨v,hv,hu⟩ := hm
  apply frozen_low (i:=i) (T:=fun l=>l=j) ⟨v,hv,fun _ e=>e.symm ▸ hu⟩ hi
    (fun _ e=>e.symm ▸ hj)
  intro w hw ht g hn hg
  by_cases he:g=j
  · rw [he,hj]
  exact ha g ⟨hn,he,w,hw,ht _ rfl,hg⟩

theorem base_high {R:I→Prop} (hm : S.meet i j) (hi : S.sl i x=2) (hj : S.sl j x=0)
    (ha : ∀ g,S.brim i j g → 0≤S.sl g x ∧ (S.sl g x=0→R g))
    (hr : S.climb i (fun g=>g=j ∨ R g)) : Site V 1 x := by
  obtain ⟨v,hv,hu⟩ := hm
  apply frozen_high (i:=i) (T:=fun l=>l=j) ⟨v,hv,fun _ e=>e.symm ▸ hu⟩ hi
    (fun _ e=>e.symm ▸ hj) _ hr
  intro w hw ht g hn hg
  by_cases he:g=j
  · exact ⟨by rw [he,hj],fun _=>.inl he⟩
  have H := ha g ⟨hn,he,w,hw,ht _ rfl,hg⟩
  exact ⟨H.1,fun h=>.inr (H.2 h)⟩

end Oda.Concrete.Smooth

