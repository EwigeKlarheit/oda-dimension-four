import P22

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

variable {α : Type*} [Fintype α] {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b : α} {β : Bool} {F G : Tone}

namespace Tests39

/-- Lexicographic strict inequalities on an arbitrary finite set of differences. -/
theorem lex {D : Set L4} (hd : D.Finite) (F G : Tone) :
    ∃ t : ℝ, ∀ x∈D, 0<F x ∨ (F x=0 ∧ 0<G x) → 0<tip G F t x := by
  obtain ⟨u,hu⟩ := (hd.image (fun x => -G x / F x)).bddAbove
  refine ⟨u+1,fun x hx h=>?_⟩
  rw [tip_at]
  rcases h with h|⟨h,p⟩
  · have hv : -G x / F x ≤ u := hu ⟨x,hx,rfl⟩
    have hb := (div_lt_iff₀ h).mp (hv.trans_lt (lt_add_one _))
    linarith only [hb]
  rw [h,mul_zero,add_zero];exact p

theorem order {A : Set L4} (hA : A.Finite) (F G : Tone) :
    ∃ U : Tone, ∀ x∈A,∀y∈A,F x<F y ∨ (F x=F y ∧ G x<G y) → U x<U y := by
  obtain ⟨t,ht⟩ := lex ((hA.prod hA).image (fun p => p.2-p.1)) F G
  refine ⟨tip G F t,fun x hx y hy he=>?_⟩
  have hh := ht _ ⟨(x,y),⟨hx,hy⟩,rfl⟩
  simp only [map_sub,sub_pos,sub_eq_zero] at hh
  exact hh (he.imp_right (fun h=>⟨h.1.symm,h.2⟩))

end Tests39


namespace Team
variable (A : S.Team z i B N T X) (R : S.Outside z i)
include A R

theorem free_test (a : α) (U J : Tone) :
    ∃ V₁ : Tone, S.FreeTone i U J V₁ ∧
      (∀ x ∈ S.zoneSites z i (B a), V₁ x < V₁ (X a)) ∧
      (∀ b, b≠a → V₁ (X b)<V₁ (X a)) := by
  obtain ⟨W,hw⟩ := S.free_choice i U J
  let D := S.zoneSites z i (B a) ∪ Set.range X
  have hf : D.Finite := (zoneSites_finite R.one (B a)).union (Set.finite_range X)
  by_cases h : S.FreeTone i U J (asTone (N a))
  · exact ⟨_,h,fun _ hx=>Int.cast_lt.mpr ((A.clean a).site hx),
      fun _ hb=>Int.cast_lt.mpr (A.below hb)⟩
  unfold FreeTone at h
  obtain ⟨p,q,hpq⟩ := not_not.mp h
  obtain ⟨t,ht⟩ := Tests39.lex (hf.image (fun x=>X a-x)) (asTone (N a)) W
  have aux (x : L4) (hx : x∈D) (h : N a x < N a (X a)) :
      tip W (asTone (N a)) t x < tip W (asTone (N a)) t (X a) :=
    sub_pos.mp (by rw [←map_sub];apply ht _ ⟨x,hx,rfl⟩;left;rw [map_sub]
                   exact sub_pos.mpr (Int.cast_lt.mpr h))
  refine ⟨_,?_,fun x hx=>aux x (.inl hx) ((A.clean a).site hx),
    fun b hb=>aux _ (.inr ⟨b,rfl⟩) (A.below hb)⟩
  rintro ⟨l,m,e⟩
  apply hw
  refine ⟨l-t*p,m-t*q,fun x hx=>?_⟩
  have ee := e x hx
  rw [tip_at,hpq _ hx] at ee
  linarith only [ee]

end Team

end Oda.Concrete.Smooth
