import J67

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
def edgeAt (S : Smooth V I) (i j : I) (t r : ℤ) (h : I) (m : ℤ) :=
  ∃ x ∈ S.plank i j t r, ∃ y ∈ S.plank i j t r,
    x ≠ y ∧ S.sl h x=m ∧ S.sl h y=m

def unitAt (S : Smooth V I) (i j : I) (t r : ℤ) (h k : I) :=
  ∃ x ∈ S.plank i j t r, S.sl h x=1 ∧ S.sl k x=0

def bothUnits (S : Smooth V I) (i j : I) (t r : ℤ) (h k : I) :=
  S.unitAt i j t r h k ∧ S.unitAt i j t r k h

namespace Combo
variable {P : Pad} {u s : ℤ} (C : S.Combo z i j t r u s P)
include C

theorem rim (a : S.Corner i j × Bool)
    (ha : P.longSide (mirror z ∘ S.slot i j u) (mirror z (S.slot i j u a))) :
    ∃ x ∈ S.plank i j u s, ∃ y ∈ S.plank i j u s, x ≠ y ∧
      (S.slot i j u a).s x=0 ∧ (S.slot i j u a).s y=0 := by
  obtain ⟨x,y,hx,hy,h,hh,hk⟩ := ha
  rw [mirror_s] at hh hk
  exact ⟨z-x,C.holds.mp hx,z-y,C.holds.mp hy,
    fun he => h (sub_right_injective he),hh,hk⟩

theorem old (a : S.Corner i j)
    (ha : P.longSide (mirror z ∘ S.slot i j u) (mirror z (S.slot i j u (a,false)))) :
    S.edgeAt i j u s a.val.1 (bump S i a.val.1 u) := by
  obtain ⟨x,hx,y,hy,hn,h₁,h₂⟩ := C.rim _ ha
  rw [slot_h_int,sub_eq_zero] at h₁ h₂
  exact ⟨x,hx,y,hy,hn,h₁,h₂⟩

theorem from_old (a : S.Corner i j) {m : ℤ} (hm : m ≤ 1)
    (he : S.edgeAt i j t r a.val.1 m) :
    P.chordAt (S.slot i j t) (mirror z (S.slot i j u (a,false))) := by
  obtain ⟨x,hx,y,hy,hn,h₁,h₂⟩ := he
  refine ⟨x,y,C.N.holds.mpr hx,C.N.holds.mpr hy,hn,?_⟩
  have := C.hd a.val.1;have := bump_bound (S:=S) (t:=u) i a.val.1
  rw [mirror_s,mirror_s,slot_h_int,slot_h_int,S.sl_sub,S.sl_sub,h₁,h₂];omega

theorem from_new (a : S.Corner i j)
    (he : S.bothUnits i j t r a.val.1 a.val.2) :
    P.chordAt (S.slot i j t) (mirror z (S.slot i j u (a,true))) := by
  obtain ⟨⟨x,hx,h₁,h₂⟩,⟨y,hy,h₃,h₄⟩⟩ := he
  have hn : x ≠ y := by intro h;subst y;omega
  refine ⟨x,y,C.N.holds.mpr hx,C.N.holds.mpr hy,hn,?_⟩
  have := C.hd a.val.1;have := C.hd a.val.2;have := S.fee_bound i a.val.1 a.val.2 u
  simp only [mirror_s,slot_sum_int,S.sl_sub,h₁,h₂,h₃,h₄];omega

end Combo

end Oda.Concrete.Smooth

