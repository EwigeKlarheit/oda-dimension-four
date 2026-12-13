import H41

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

theorem plane_of {x : L4} : (A.pad h).site (z-x) ↔ (B.pad h).site x := by
  rw [pad,pad,deck_site,deck_site,A.first,A.second,B.first,B.second,map_sub,map_sub]
  have hw : 2 * S.height W.a - W.p z = 3 := W.da
  have hu : 2 * S.height U.a - U.p z = 3 := U.da
  omega

theorem constraints (i : I) :
    ∃ c : ℤ, (∀ y, (A.pad h).holds (bank S) y → S.row i y ≤ c) ∧
      (∃ y, (A.pad h).holds (bank S) y ∧ S.row i y = c) := by
  obtain ⟨M,hm,_⟩ := A.top h (S.normal i)
  refine ⟨S.row i M.x,?_,M.x,M.hx,rfl⟩
  intro y hy
  have := hm _ ((A.body h).mp ((A.pad h).real_of_int _ hy))
  rw [normal,extend_at,extend_at] at this;exact_mod_cast this

theorem strictly (i : I) (y : L4) (hy : y ∈ A.crew h) :
    S.row i y + 1 ≤ (A.constraints h i).choose ∨
    ∀ d ∈ W.vert U, S.normal i d = 0 := by
  obtain ⟨M,hm,_⟩ := A.top h (S.normal i)
  have hx := (A.constraints h i).choose_spec.1 _ M.hx
  by_cases h' : S.row i y < S.row i M.x
  · left;omega
  right
  have ht : (A.pad h).body (bank S) (embed y) := by
    refine ⟨hy.1,fun k => ?_⟩
    rw [Row.at_int];exact_mod_cast (hy.2 k).le
  have go (d : R4) (hd : d ∈ W.vert U) : S.normal i d ≤ 0 := by
    by_contra! hi
    obtain ⟨t,k,h₀,hp,_,hk⟩ := (A.pad h).hit _ (W.deck_bounded U h A.x)
      (show d ∈ (A.pad h).axis by rw [A.axis h];exact hd)
      (fun he => by rw [he,map_zero] at hi;exact hi.false) ht
    have ht' : 0 < t := h₀.lt_of_ne (by
      intro he;rw [← he,zero_smul,add_zero,Row.at_int,Int.cast_eq_zero] at hk
      exact (hy.2 k).ne' hk)
    have he := hm _ ((A.body h).mp hp)
    rw [map_add,map_smul,smul_eq_mul] at he
    have hq : S.normal i (embed M.x) ≤ S.normal i (embed y) := by
      rw [normal,extend_at,extend_at];exact_mod_cast le_of_not_gt h'
    linarith [mul_pos ht' hi]
  intro d hd
  have := go _ ((W.vert U).neg_mem hd)
  rw [map_neg] at this
  exact (go _ hd).antisymm (neg_nonpos.mp this)

end Over

end Oda.Concrete.Smooth.Walls

