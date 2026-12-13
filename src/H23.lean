import H22

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B : I → Row)

theorem side_peak (hw : P.wheel B) (f : R4 →ₗ[ℝ] ℝ) (i : I) :
    ∃ e, ∃ M : P.Mount B i e, ∀ p, P.body B p → (B i).r p = 0 → f p ≤ f (embed M.x) := by
  obtain ⟨e,⟨M⟩,⟨N⟩⟩ := hw i
  have best (v : L4) (X : P.Mount B i v) (h : f (embed v) ≤ 0)
      (p) (hp : P.body B p) (hi : (B i).r p = 0) : f p ≤ f (embed X.x) := by
    have hc := X.coords (P.diff hp.1 X.hx.1)
    simp only [Row.diff_real,Row.at_int,X.tight,X.join,hi,Int.cast_zero,sub_zero,
      zero_smul,zero_add] at hc
    rw [← sub_nonpos,← map_sub,hc,map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hp.2 _) h
  rcases le_total (f (embed e)) 0 with h|h
  · exact ⟨e,M,best _ M h⟩
  exact ⟨-e,N,best _ N (by rw [map_neg,map_neg];exact neg_nonpos.mpr h)⟩

theorem peak [Fintype I] [Nonempty I] (hb : P.bounded B) (hw : P.wheel B)
    (f : R4 →ₗ[ℝ] ℝ) :
    ∃ i e, ∃ M : P.Mount B i e, ∀ p, P.body B p → f p ≤ f (embed M.x) := by
  classical
  choose e M he using P.side_peak B hw f
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun k => f (embed (M k).x)) Finset.univ_nonempty
  refine ⟨i,e i,M i,?_⟩
  intro p hp
  have move (u : R4) (hu : u ∈ P.axis) (hne : u ≠ 0) (hs : 0 ≤ f u) :
      f p ≤ f (embed (M i).x) := by
    obtain ⟨t,j,ht,hq,_,hj⟩ := P.hit B hb hu hne hp
    refine le_trans ?_ ((he j _ hq hj).trans (hi j (Finset.mem_univ j)))
    rw [map_add,map_smul,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht hs)
  rcases le_total 0 (f (embed (e i))) with h|h
  · exact move _ (M i).inside (e_ne (M i).nonzero) h
  exact move _ (P.axis.neg_mem (M i).inside) (neg_ne_zero.mpr (e_ne (M i).nonzero))
    (by rw [map_neg];exact neg_nonneg.mpr h)

end Pad

end Oda.Concrete.Planar

