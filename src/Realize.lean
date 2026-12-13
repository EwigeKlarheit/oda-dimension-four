import Transference

/-! Extend Selling's rank-three identity from the kernel lattice to its
real span. This step needs no assumption on the rationality of the foot. -/
noncomputable section
set_option autoImplicit false
open Module
namespace Oda.Parity.Selling

variable {M X : Type*} [AddCommGroup M] [AddCommGroup X] [Module ℝ X]

structure Realization (G : Metric M) (X : Type*) [AddCommGroup X] [Module ℝ X] where
  e : M →+ X
  form : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  ext : (M →+ ℤ) →+ (X →ₗ[ℝ] ℝ)
  agrees : ∀ a b, form (e a) (e b) = G.g a b
  row : ∀ f a, ext f (e a) = (f a:ℝ)
  spans : ∀ x : X, x ∈ Submodule.span ℝ (Set.range e)

variable {G : Metric M} (A : Realization G X)
  {ι : Type*} [Fintype ι] (f : ι → M →+ ℤ) (p : ι → ℝ)

theorem polarize (h : ∀ x, G.g x x = ∑ i, p i * (f i x:ℝ)^2) (x y : M) :
    G.g x y = ∑ i, p i * (f i x:ℝ) * (f i y:ℝ) := by
  have ha := h (x+y)
  simp only [map_add, AddMonoidHom.add_apply, G.symm y x, Int.cast_add] at ha
  have he : (∑ i, p i * ((f i x:ℝ)+(f i y:ℝ))^2) =
      (∑ i, p i * (f i x:ℝ)^2) + (∑ i, p i * (f i y:ℝ)^2) +
      2 * (∑ i, p i * (f i x:ℝ) * (f i y:ℝ)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith [h x,h y]

theorem Realization.gram (h : ∀ x, G.g x x = ∑ i, p i * (f i x:ℝ)^2) (x y : X) :
    A.form x y = ∑ i, p i * A.ext (f i) x * A.ext (f i) y := by
  refine Submodule.span_induction₂
    (p := fun u v _ _ => A.form u v = ∑ i, p i * A.ext (f i) u * A.ext (f i) v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (A.spans x) (A.spans y)
  · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    simp only [A.agrees,A.row]
    exact polarize f p h u v
  · intro _ _; simp
  · intro _ _; simp
  · intro a b c _ _ _ ha hb
    simp only [map_add,LinearMap.add_apply,ha,hb,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro a b c _ _ _ ha hb
    simp only [map_add,ha,hb,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro t a b _ _ ha
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,ha,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro t a b _ _ ha
    simp only [map_smul,smul_eq_mul,ha,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem Realization.parseval (h : ∀ x, G.g x x = ∑ i, p i * (f i x:ℝ)^2) (x : X) :
    A.form x x = ∑ i, p i * (A.ext (f i) x)^2 := by
  rw [A.gram f p h]
  simp only [sq,mul_assoc]

def Realization.cols : X →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi (fun i => √(p i) • A.ext (f i))

theorem envelope_square {W : Submodule ℝ (ι → ℝ)} {m : ι → ℝ}
    (henv : ∀ w ∈ W, ∀ i, 2 * w i ≤ m i + energy w)
    (v : ι → ℝ) (hv : v ∈ W) (i : ι) : (v i)^2 ≤ m i * energy v := by
  have h₀ : 0 ≤ energy v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases h₀.eq_or_lt with e | pos
  · have hs : (v i)^2 ≤ energy v :=
      Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← e] at hs ⊢
    simpa using hs
  · let t := v i / energy v
    have hq := henv (t • v) (W.smul_mem _ hv) i
    rw [Pi.smul_apply,smul_eq_mul,energy_smul] at hq
    have heq : t * energy v = v i := div_mul_cancel₀ _ pos.ne'
    have hs : t^2 * energy v = t * v i := by rw [sq,mul_assoc,heq]
    rw [hs] at hq
    have hle : t * v i ≤ m i := by linarith
    have hscale := mul_le_mul_of_nonneg_right hle pos.le
    rw [mul_right_comm,heq,← sq] at hscale
    exact hscale

theorem Realization.envelope {a b c : M} (H : Basis3 a b c)
    (hp : ∀ i, 0 ≤ p i) (h : ∀ x, G.g x x = ∑ i, p i * (f i x:ℝ)^2) :
    ∃ m : ι → ℝ, (∑ i, m i) ≤ 3 ∧ (∀ i, 0 ≤ m i) ∧
      ∀ i x, p i * (A.ext (f i) x)^2 ≤ m i * A.form x x := by
  obtain ⟨W,hdim,hW⟩ := image_space H (columns f p)
  have hw (x : X) : A.cols f p x ∈ W := by
    refine Submodule.span_induction (p := fun y _ => A.cols f p y ∈ W)
      ?_ ?_ ?_ ?_ (A.spans x)
    · rintro _ ⟨u,rfl⟩
      have he : A.cols f p (A.e u) = columns f p u := by
        ext i
        simp [Realization.cols,A.row,columns]
      rw [he]
      exact hW u
    · change A.cols f p 0 ∈ W
      rw [map_zero]; exact W.zero_mem
    · intro u v _ _ hu hv
      rw [map_add]
      exact W.add_mem hu hv
    · intro t u _ hu
      rw [map_smul]
      exact W.smul_mem _ hu
  obtain ⟨m,hm,henv⟩ := Oda.Parity.envelope W
  have hn (i) : 0 ≤ m i := by simpa [energy] using henv 0 W.zero_mem i
  refine ⟨m,hm.trans (by exact_mod_cast hdim),hn,?_⟩
  intro i x
  let v := A.cols f p x
  have hi : (v i)^2 = p i * (A.ext (f i) x)^2 := by
    change (√(p i) * A.ext (f i) x)^2 = _
    rw [mul_pow,Real.sq_sqrt (hp i)]
  have he : energy v = A.form x x := by
    rw [A.parseval f p h]
    apply Finset.sum_congr rfl
    intro j _
    change (√(p j) * A.ext (f j) x)^2 = _
    rw [mul_pow,Real.sq_sqrt (hp j)]
  rw [← hi,← he]
  have h₀ : 0 ≤ energy v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases h₀.eq_or_lt with e | pos
  · have hs : (v i)^2 ≤ energy v :=
      Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← e] at hs ⊢
    simpa using hs
  · let t := v i / energy v
    have hq := henv (t • v) (W.smul_mem _ (hw x)) i
    rw [Pi.smul_apply,smul_eq_mul,energy_smul] at hq
    have heq : t * energy v = v i := div_mul_cancel₀ _ pos.ne'
    have hs : t^2 * energy v = t * v i := by rw [sq,mul_assoc,heq]
    rw [hs] at hq
    have hle : t * v i ≤ m i := by linarith
    have hscale := mul_le_mul_of_nonneg_right hle pos.le
    rw [mul_right_comm,heq,← sq] at hscale
    exact hscale

end Oda.Parity.Selling
