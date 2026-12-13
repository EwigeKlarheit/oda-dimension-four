import J16

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Oda.Parity.Selling

theorem far_width (hd : ∀ i, 3 ≤ S.D z i) (hn : ¬S.correction z)
    {j : I} (hj : S.aligned z j)
    (f : R4 →ₗ[ℝ] ℝ) (hf : standard.oddOn z f) (h₁ : f ≠ S.normal j) (h₂ : f ≠ -S.normal j) :
    ∃ x, (∀ i, |S.normal i x| ≤ (S.D z i:ℝ)) ∧ 9/2 ≤ f x := by
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  obtain ⟨p,hp,rfl⟩ := hf
  have he : S.foreignRow z p := by
    intro i hi e
    rcases hj _ hi with ha|ha
    · exact h₁ (congrArg extend (e.trans ha))
    apply h₂
    change extend p = -extend (S.row j)
    rw [e.trans ha,map_neg]
  have he' : S.foreignRow z (-p) := by
    intro i hi e
    rcases hj _ hi with ha|ha
    · apply h₂
      change extend p = -extend (S.row j)
      have h : p = -S.row j := by rw [←ha,←e,neg_neg]
      rw [h,map_neg]
    exact h₁ (congrArg extend (neg_inj.mp (e.trans ha)))
  exact Wall.lens (gap_endpoint hd hp he he' hn) _ _ (S.chart z).feasible

theorem aligned_split (hd : ∀ i, 3 ≤ S.D z i) (hn : ¬S.correction z)
    {j : I} (hj : S.aligned z j) : Split V z := by
  classical
  let g := S.normal j
  let c := fun f : R4 →ₗ[ℝ] ℝ => if f = g ∨ f = -g then (3:ℝ) else 9/2
  let d := fun i => depth z embed S.normal (fun i => (S.height i:ℝ)) i
  have he (i) : d i = (S.D z i:ℝ) := (S.D_eq z i).symm
  have hr (i) : 1 ≤ d i := by
    rw [he];exact_mod_cast (show 1 ≤ S.D z i by have := hd i;omega)
  have hc (f : R4 →ₗ[ℝ] ℝ) (_ : standard.oddOn z f) : c f ≤ 9/2 := by unfold c;split <;> norm_num
  have hu (f) (hf : standard.oddOn z f) : ∃ x, (∀ i, |S.normal i x| ≤ d i) ∧ c f ≤ f x := by
    simp_rw [he]
    unfold c;split
    · exact S.support3 z (fun i => .inr (by have := hd i;omega)) f hf
    rename_i h
    exact far_width hd hn hj f hf (fun h' => h (.inl h')) (fun h' => h (.inr h'))
  obtain ⟨_,_,_,v,hs,hf,hw,hi⟩ := finite_selection (Coordinates.four basis4) hr hc hu
  have hprof : Profile (standard.oddOn z) (width v) caps := by
    apply profile_one _ g
    · intro f h;exact le_trans (show 3 ≤ c f by unfold c;split <;> norm_num) (hw f h)
    intro f h h' h''
    simpa only [c,if_neg (not_or_intro h' h'')] using hw f h
  obtain ⟨x,y,hx,hy,hxy⟩ := Realization.split_profile basis4 hs hf
    (fun k => by unfold caps;split <;> norm_num) hprof
    (by norm_num [Fin.sum_univ_succ,caps]) S.normal _ (fun i => zero_le_one.trans (hr i)) hi
  exact ⟨x,y,one_site.mpr ((S.exact_hull _).mpr hx),one_site.mpr ((S.exact_hull _).mpr hy),hxy⟩

end Oda.Concrete.Smooth

