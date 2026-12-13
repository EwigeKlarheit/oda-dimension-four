import Profile

/-! Unimodular reduction of a single integer row, independent of metric.
A shortest odd row will automatically have content one. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Selling

abbrev K3 := Fin 3 → ℤ
abbrev K4 := K3 × ℤ
def top4 : K4 := (0,1)
def unit3 (i : Fin 3) : K3 := Pi.single i 1
def col4 (i : Fin 3) : K4 := (unit3 i,0)

theorem standard3 : Basis3 (unit3 0) (unit3 1) (unit3 2) where
  spans x := by
    refine ⟨x 0,x 1,x 2,?_⟩
    ext i
    fin_cases i <;> simp [unit3]
  independent u v w h := by
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    simp [unit3] at h₀ h₁ h₂
    exact ⟨h₀,h₁,h₂⟩

def pivot (i : Fin 3) (q : ℤ) : K4 ≃+ K4 where
  toFun x := (Function.update x.1 i x.2, x.1 i - q*x.2)
  invFun u := (Function.update u.1 i (u.2+q*u.1 i), u.1 i)
  left_inv x := by ext j; · by_cases h : j = i <;> simp [h]
                   · simp
  right_inv u := by ext j; · by_cases h : j = i <;> simp [h]
                    · simp
  map_add' x y := by
    ext j
    · by_cases h : j = i
      · subst j; simp
      · simp [h]
    · simp; ring

theorem pivot_eval (i : Fin 3) (q : ℤ) :
    pivot i q top4 = col4 i - q • top4 := by
  change (Function.update (0 : K3) i 1, (0 : K3) i - q*1) = _
  ext j
  · by_cases h : j = i
    · subst j; simp [col4,unit3,top4]
    · simp [h,col4,unit3,top4]
  · simp [col4,top4]

def shear4 (q : K3) : K4 ≃+ K4 where
  toFun x := (x.1,x.2-∑ i, x.1 i*q i)
  invFun x := (x.1,x.2+∑ i, x.1 i*q i)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]; ring

variable {M : Type*} [AddCommGroup M]

theorem row_eq4 (p : M →+ ℤ) (B : K4 ≃+ M) (x : K4) :
    p (B x) = (∑ i, x.1 i*p (B (col4 i))) + x.2*p (B top4) := by
  have hx : x = (∑ i, x.1 i • col4 i) + x.2 • top4 := by
    rw [Fin.sum_univ_three]
    ext j
    · fin_cases j <;> simp [col4, unit3, top4]
    · simp [col4,top4]
  conv_lhs => rw [hx]
  simp only [map_add,map_sum,map_zsmul]
  simp only [zsmul_eq_mul,Int.cast_id]

theorem reduce4 (p : M →+ ℤ) (B : K4 ≃+ M) (z : M) (hz : p z ≠ 0) :
    ∃ (b : K4 ≃+ M) (d : ℤ), 0 < d ∧ ∀ x, p (b x) = d*x.2 := by
  classical
  have hex : ∃ b : K4 ≃+ M, p (b top4) ≠ 0 := by
    by_contra! hn
    have he : ∀ i, p (B (col4 i)) = 0 := by
      intro i
      simpa [AddEquiv.trans_apply,pivot_eval] using hn ((pivot i 0).trans B)
    have hx := row_eq4 p B (B.symm z)
    simp [he,hn] at hx
    exact hz hx
  have hs : ∃ n : ℕ, 0 < n ∧ ∃ b : K4 ≃+ M, p (b top4) = (n:ℤ) := by
    obtain ⟨b,hb⟩ := hex
    rcases lt_or_gt_of_ne hb with h|h
    · refine ⟨(-p (b top4)).toNat,by omega,b.trans (AddEquiv.neg M),?_⟩
      change p (-(b top4)) = _
      rw [map_neg]
      omega
    · exact ⟨(p (b top4)).toNat,by omega,b,by omega⟩
  obtain ⟨hn,b,hb⟩ := Nat.find_spec hs
  let d : ℤ := Nat.find hs
  have hd : 0 < d := by unfold d; exact_mod_cast hn
  let c : K3 := fun i => p (b (col4 i))
  let q : K3 := fun i => c i / d
  have he : ∀ i, c i = d*q i := by
    intro i
    have hid : c i % d + d * q i = c i := Int.emod_add_mul_ediv _ _
    have hlt := Int.emod_lt_of_pos (c i) hd
    have hnn := Int.emod_nonneg (c i) hd.ne'
    by_contra hnz
    have hr : p (((pivot i (q i)).trans b) top4) = c i % d := by
      rw [AddEquiv.trans_apply,pivot_eval,map_sub,map_sub,map_zsmul,map_zsmul,hb,zsmul_eq_mul,Int.cast_id]
      change c i - q i * d = _
      rw [mul_comm]
      omega
    have hmin := Nat.find_min' hs (m := (c i % d).toNat)
      ⟨by omega,(pivot i (q i)).trans b,by omega⟩
    have hm : d ≤ ((c i % d).toNat : ℤ) := by unfold d; exact_mod_cast hmin
    omega
  refine ⟨(shear4 q).trans b,d,hd,?_⟩
  intro x
  rw [AddEquiv.trans_apply,row_eq4 p b]
  change (∑ i, x.1 i*c i) + (x.2-∑ i, x.1 i*q i) * p (b top4) = d*x.2
  have hmul : (∑ i, x.1 i*c i) = (∑ i, x.1 i*q i) * d := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [he]; ring
  rw [hmul,show p (b top4) = d from hb]
  ring

theorem quotient_odd (d t k : ℤ) (h : d*t = 2*k+1) : ∃ j : ℤ, t = 2*j+1 := by
  by_cases ht : t % 2 = 0
  · have he : t = 2*(t/2) := by omega
    have hf : 2*(d*(t/2)) = 2*k+1 := by
      rw [← h]
      calc 2*(d*(t/2)) = d*(2*(t/2)) := by ring
           _ = _ := by rw [← he]
    omega
  · exact ⟨t/2,by omega⟩

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {G : Metric M}

namespace Realization
variable (A : Realization G X)

/-- The scalar witness is a *least* bound against the real quadratic form.
It is minimized over the odd integer covectors only. -/
structure LeastRow (z : M) (p : M →+ ℤ) (s : ℝ) : Prop where
  odd : ∃ k : ℤ, p z = 2*k+1
  pos : 0 < s
  upper : ∀ x, (A.ext p x)^2 ≤ s*A.form x x
  minimal : ∀ f : M →+ ℤ, (∃ k : ℤ, f z = 2*k+1) → ∀ B : ℝ,
    (∀ x, (A.ext f x)^2 ≤ B*A.form x x) → s ≤ B

theorem adaptedBasis (B : K4 ≃+ M) {z : M} {p : M →+ ℤ} {s : ℝ}
    (h : A.LeastRow z p s) : ∃ b : K4 ≃+ M, ∀ x, p (b x) = x.2 := by
  obtain ⟨k,hk⟩ := h.odd
  obtain ⟨b,d,hd,hb⟩ := reduce4 p B z (by omega)
  let f : M →+ ℤ := (AddMonoidHom.snd K3 ℤ).comp b.symm.toAddMonoidHom
  have hp : p = d • f := by
    ext x
    change p x = d*(b.symm x).2
    simpa using hb (b.symm x)
  have hdiv : ∀ x, p x = d*f x := by rw [hp]; simp
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm := h.minimal f (quotient_odd d (f z) k ((hdiv z).symm.trans hk)) (s/(d:ℝ)^2)
  have hm' : s ≤ s/(d:ℝ)^2 := by
    apply hm
    intro x
    have hu := h.upper x
    rw [hp,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,LinearMap.smul_apply,smul_eq_mul,
        mul_pow] at hu
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hdR),mul_comm]
    exact hu
  have hd1 : d = 1 := by
    rw [le_div_iff₀ (sq_pos_of_pos hdR)] at hm'
    by_contra hne
    have htwo : (2:ℝ) ≤ d := by exact_mod_cast (show (2:ℤ) ≤ d by omega)
    have h₂ : 1 < (d:ℝ)^2 := by nlinarith
    exact (not_lt_of_ge hm') (by simpa using mul_lt_mul_of_pos_left h₂ h.pos)
  exact ⟨b,fun x => by rw [hb,hd1,one_mul]⟩

end Realization
end Oda.Parity.Selling
