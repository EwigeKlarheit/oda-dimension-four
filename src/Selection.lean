import Lens

/-! A symmetric finite selection inside strips. The support bounds may
depend on the odd row, provided that they are bounded above uniformly.
This avoids needing vertex enumeration for the lens. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
open Selling
universe u
variable {I X : Type*} {M : Type u} [AddCommGroup X] [Module ℝ X] [AddCommGroup M]
  {G : Selling.Metric M} {A : Realization G X} (B : Coordinates M)
  {z : M} {r : I → X →ₗ[ℝ] ℝ} {d : I → ℝ}

theorem rows_separate :
    Function.Injective (fun p : M →+ ℤ => fun i => p (B.vec i)) := by
  intro p q he
  ext x
  rw [B.expansion x,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [map_zsmul,map_zsmul,show p (B.vec i) = q (B.vec i) from congrFun he i])

def small (z : M) (R : ℝ) :=
  {p : M →+ ℤ | (∃ k : ℤ, p z = 2*k+1) ∧ ∀ i, |(p (B.vec i):ℝ)| ≤ R}

theorem small_finite (z : M) (R : ℝ) : (small B z R).Finite := by
  obtain ⟨n,hn⟩ := exists_int_gt R
  let box := Set.univ.pi (fun _ : B.I => Set.Icc (-n) n)
  have hbox : box.Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  apply (hbox.preimage (rows_separate B).injOn).subset
  intro p hp
  apply Set.mem_univ_pi.mpr
  intro i
  have h := abs_le.mp ((hp.2 i).trans hn.le)
  change -n ≤ p (B.vec i) ∧ p (B.vec i) ≤ n
  exact_mod_cast h

theorem anchors [Fintype I] (A : Realization G X) (hd : ∀ i, 1 ≤ d i) :
    ∃ R : ℝ, 0 < R ∧ ∀ i j, |r i (R⁻¹ • A.e (B.vec j))| ≤ d i := by
  let c := fun i j => |r i (A.e (B.vec j))|
  let R := 1 + ∑ i, ∑ j, c i j
  have h : ∀ i j, 0 ≤ c i j := fun _ _ => abs_nonneg _
  have hs (i) : 0 ≤ ∑ j, c i j := Finset.sum_nonneg (fun j _ => h i j)
  have hr : 0 < R := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _ => hs i))
  refine ⟨R,hr,?_⟩
  intro i j
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div]
  apply le_trans _ (hd i)
  rw [div_le_iff₀ hr,one_mul]
  have h₁ : c i j ≤ ∑ j, c i j := Finset.single_le_sum
    (f := c i) (fun k _ => h i k) (Finset.mem_univ j)
  have h₂ : (∑ j, c i j) ≤ ∑ i, ∑ j, c i j :=
    Finset.single_le_sum (f := fun i => ∑ j, c i j) (fun k _ => hs k) (Finset.mem_univ i)
  exact h₁.trans (h₂.trans (le_add_of_nonneg_left zero_le_one))

include B in
/-- Extract one polytope realizing all required lower bounds simultaneously. -/
theorem finite_selection [Fintype I] {C : ℝ} {c : (X →ₗ[ℝ] ℝ) → ℝ}
    (hd : ∀ i, 1 ≤ d i) (hc : ∀ f, A.oddOn z f → c f ≤ C)
    (hu : ∀ f, A.oddOn z f → ∃ x, (∀ i, |r i x| ≤ d i) ∧ c f ≤ f x) :
    ∃ (W : Type u) (_ : Fintype W) (_ : Nonempty W) (v : W → X),
      (∀ i, ∃ j, v j = -v i) ∧
      (∀ g : X →ₗ[ℝ] ℝ, g ≠ 0 → ∃ i, g (v i) ≠ 0) ∧
      (∀ f, A.oddOn z f → c f ≤ width v f) ∧
      (∀ i j, |r i (v j)| ≤ d i) := by
  classical
  obtain ⟨R,hr,ha⟩ := anchors B (r := r) A hd
  let S := small B z (C*R)
  letI : Fintype S := (small_finite B z (C*R)).fintype
  choose x hx hw using fun p : S => hu (A.ext p.val) ⟨p.val,p.property.1,rfl⟩
  let E := Option (B.I ⊕ S)
  let b : E → X  := fun t => Option.elim t 0 (Sum.elim (fun i => R⁻¹ • A.e (B.vec i)) x)
  let v : Bool × E → X := fun a => if a.1 then b a.2 else -b a.2
  have high (f : X →ₗ[ℝ] ℝ) (i : E) : |f (b i)| ≤ width v f := by
    have h₁ : f (b i) ≤ width v f := width_le v f (true,i)
    have h₂ : f (-b i) ≤ width v f := width_le v f (false,i)
    rw [map_neg] at h₂
    exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩
  refine ⟨Bool × E,inferInstance,inferInstance,v,?_,?_,?_,?_⟩
  · rintro ⟨h,i⟩
    exact ⟨(!h,i),by cases h <;> simp [v]⟩
  · intro g hg
    by_contra! hn
    apply hg
    rw [A.coord_real B g]
    apply Finset.sum_eq_zero
    intro i _
    have hh : g (R⁻¹ • A.e (B.vec i)) = 0 := hn (true,some (Sum.inl i))
    rw [map_smul,smul_eq_mul] at hh
    rw [(mul_eq_zero.mp hh).resolve_left (inv_ne_zero hr.ne'),zero_smul]
  · rintro _ ⟨p,hp,rfl⟩
    by_cases h : ∀ i, |(p (B.vec i):ℝ)| ≤ C*R
    · let k : S := ⟨p, hp,h⟩
      exact (hw k).trans (width_le v (A.ext p) (true,some (Sum.inr k)))
    push Not at h
    obtain ⟨i,hi⟩ := h
    have hm : |A.ext p (R⁻¹ • A.e (B.vec i))| ≤ width v (A.ext p) :=
      high _ (some (Sum.inl i))
    rw [map_smul,A.row,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div] at hm
    exact (hc _ ⟨p,hp,rfl⟩).trans (((le_div_iff₀ hr).mpr hi.le).trans hm)
  · have bound (i) (t : E) : |r i (b t)| ≤ d i := by
      rcases t with _|⟨j|k⟩
      · simpa [b] using zero_le_one.trans (hd i)
      · exact ha i j
      exact hx k i
    rintro i ⟨h,t⟩
    cases h <;> simpa [v] using bound i t

end Oda.Parity.Wall

