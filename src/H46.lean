import H45

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

theorem discover {y : L4} (hy : (A.pad h).site y)
    (hx : ¬(A.pad h).holds (bank S) y) :
    ∃ N : (A.pad h).Tip (bank S), (bank S N.i).s y < 0 := by
  obtain ⟨k,hk⟩ : ∃ k, (bank S k).s y < 0 := by
    by_contra! hp;exact hx ⟨hy,hp⟩
  obtain ⟨N,_,_,h₁,h₂⟩ := lead A h (S.normal k)
  by_cases hi : (bank S N.i).s y < 0
  · exact ⟨N,hi⟩
  refine ⟨flipped N,show (bank S N.j).s y < 0 from ?_⟩
  by_contra! hj
  have h₀ := row_order h₁ h₂
  have hp := N.asMount.point k hy
  change (bank S k).s y = (bank S k).s N.x + (bank S N.i).s y * (bank S k).n N.d
    + (bank S N.j).s y * (bank S k).n N.e at hp
  apply hk.not_ge;rw [hp]
  exact add_nonneg (add_nonneg (N.hx.2 _) (mul_nonneg (le_of_not_gt hi) (h₀.2.trans h₀.1)))
    (mul_nonneg hj h₀.2)

theorem detect {y : L4} (hy : (A.pad h).site y)
    (hx : ¬(A.pad h).holds (bank S) y) :
    ∃ k, (bank S k).s y < 0 ∧
      (∃ d : L4, embed d ∈ W.vert U ∧ (bank S k).n d = 1) ∧
      (∃ p, W.fiber U (3/2) p ∧ (bank S k).r p = 0) := by
  obtain ⟨N,hN⟩ := discover A h hy hx
  obtain ⟨L⟩ := go N (σ:=1) (.inl rfl)
  have hi : Kind N 1 0 L.route.i := L.start.symm ▸ L.base.left
  refine ⟨L.route.i,?_,⟨N.d,upright N,hi.2.1⟩,L.route.atT (1/2),⟨L.endpt,?_⟩,(L.route.rows _).1⟩
  · have hp := N.asMount.point L.route.i hy
    change (bank S L.route.i).s y = (bank S L.route.i).s N.x +
      (bank S N.i).s y * (bank S L.route.i).n N.d +
      (bank S N.j).s y * (bank S L.route.i).n N.e at hp
    rwa [hp,hi.1,hi.2.1,hi.2.2,mul_zero,add_zero,mul_one,zero_add]
  have hh := ((A.body h).mp ((A.pad h).real_of_int _ N.hx)).2
  rw [Track.atT,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    hh.1,hh.2,at_vec,at_vec,L.route.wi,L.route.uj]
  norm_num;constructor <;> linarith

end Over

end Oda.Concrete.Smooth.Walls

