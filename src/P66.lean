import P65

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

theorem critical (h : A.Finite) (pos : (upper A H w).Nonempty)
    (r : ℤ) (h₀ : ∀x, Wins A H w F x → P x≤r)
    (h₁ : ∀x, Wins A H w G x → r<P x) :
    ∃ t∈Set.Ioo (0:ℝ) 1, ∃x y, Wins A H w (braid F G t) x ∧ P x≤r ∧
                              Wins A H w (braid F G t) y ∧ r<P y := by
  have f : (upper A H w).Finite := h.subset (fun _ h=>h.1)
  let D := f.toFinset.filter (fun x=>P x≤r)
  let E := f.toFinset.filter (fun x=>r<P x)
  obtain ⟨x,hx⟩ := winner h pos F
  obtain ⟨y,hy⟩ := winner h pos G
  have hd : D.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr hx.1,h₀ _ hx⟩⟩
  have he : E.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr hy.1,h₁ _ hy⟩⟩
  let R := fun (x:L4) (t:ℝ) => ray H w (braid F G t) x
  have hc (x) : Continuous (R x) :=
    ((braid_continuous _ _ x).sub (braid_continuous _ _ w)).div_const _
  let g := D.sup' hd R - E.sup' he R
  have gc : Continuous g := (Continuous.finset_sup' hd (fun x _=>hc x)).sub
    (Continuous.finset_sup' he (fun x _=>hc x))
  have g₀ : 0≤g 0 := by
    rw [show g 0= (D.sup' hd R) 0-(E.sup' he R) 0 from rfl,
      sub_nonneg,Finset.sup'_apply,Finset.sup'_apply]
    apply Finset.sup'_le
    intro p hp
    refine le_trans ?_ (Finset.le_sup' _ (show x∈D from
      Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr hx.1,h₀ _ hx⟩))
    simp only [R,braid_zero]
    exact hx.2 _ (f.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
  have g₁ : g 1≤0 := by
    rw [show g 1= (D.sup' hd R) 1-(E.sup' he R) 1 from rfl,
      sub_nonpos,Finset.sup'_apply,Finset.sup'_apply]
    apply Finset.sup'_le
    intro p hp
    refine le_trans ?_ (Finset.le_sup' _ (show y∈E from
      Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr hy.1,h₁ _ hy⟩))
    simp only [R,braid_one]
    exact hy.2 _ (f.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
  obtain ⟨t,ht,hg⟩ := intermediate_value_Icc' zero_le_one gc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨g₁,g₀⟩)
  have eq : D.sup' hd (fun x=>R x t) = E.sup' he (fun x=>R x t) := by
    rw [←Finset.sup'_apply,←Finset.sup'_apply]
    exact sub_eq_zero.mp hg
  obtain ⟨u,hu,eu⟩ := Finset.exists_mem_eq_sup' hd (fun x=>R x t)
  obtain ⟨v,hv,ev⟩ := Finset.exists_mem_eq_sup' he (fun x=>R x t)
  have lo : ∀p∈upper A H w,R p t ≤ R u t := by
    intro p hp
    rw [←eu]
    rcases le_or_gt (P p) r with l|l
    · exact Finset.le_sup' (fun x=>R x t) (show p∈D from Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr hp,l⟩)
    rw [eq]
    exact Finset.le_sup' (fun x=>R x t) (show p∈E from Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr hp,l⟩)
  obtain ⟨iu,pu⟩ := Finset.mem_filter.mp hu
  obtain ⟨iv,pv⟩ := Finset.mem_filter.mp hv
  have wu : Wins A H w (braid F G t) u := ⟨f.mem_toFinset.mp iu,lo⟩
  have wv : Wins A H w (braid F G t) v := ⟨f.mem_toFinset.mp iv,fun p hp=>
    (lo p hp).trans_eq (eu.symm.trans (eq.trans ev))⟩
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,u,v,wu,pu,wv,pv⟩
  · intro e;rw [←e,braid_zero] at wv;exact pv.not_ge (h₀ _ wv)
  intro e;rw [e,braid_one] at wu;exact pu.not_gt (h₁ _ wu)

end Ridge38

end Oda.Concrete.Smooth
