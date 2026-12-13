import H44

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

theorem Cut.peak {T : Finset I} (G : B.Cut h T) (k : I) :
    ∃ M : (B.pad h).Tip (bank S), M.i ∈ T ∧ M.j ∈ T ∧
      S.normal k (embed M.d) ≤ S.normal k (embed M.e) ∧ S.normal k (embed M.e) ≤ 0 := by
  letI : Nonempty T := G.inhabited
  let C : T → Row := fun i => bank S i
  obtain ⟨i,e,M,hm⟩ := (B.pad h).peak C G.bounded G.wheel (S.normal k)
  have full := fun {x} (hx : (B.pad h).holds C x) => Cut.holds B h G hx
  let N : (B.pad h).Tip (bank S) := ⟨i,M.k,M.x,M.d,e,full M.hx,full (M.other G.wheel),full M.hx',
    M.tight,M.join,M.hd,M.inside,M.de,M.dk,M.ee,M.ek⟩
  have step (d : L4) (hd : (B.pad h).holds C (M.x+d)) : S.normal k (embed d) ≤ 0 := by
    have := hm _ ((B.pad h).real_of_int C hd)
    rw [map_add,map_add] at this;linarith
  rcases le_total (S.normal k (embed M.d)) (S.normal k (embed e)) with h'|h'
  · exact ⟨N,i.property,M.k.property,h',step _ M.hx'⟩
  exact ⟨flipped N,M.k.property,i.property,h',step _ (M.other G.wheel)⟩

omit [Fintype I] in
theorem row_order {d e : L4} {k : I}
    (h₁ : S.normal k (embed d) ≤ S.normal k (embed e)) (h₂ : S.normal k (embed e) ≤ 0) :
    (bank S k).n e ≤ (bank S k).n d ∧ 0 ≤ (bank S k).n e := by
  simp only [normal,extend_at] at h₁ h₂
  exact ⟨neg_le_neg (by exact_mod_cast h₁),neg_nonneg.mpr (by exact_mod_cast h₂)⟩

end Over

end Oda.Concrete.Smooth.Walls

