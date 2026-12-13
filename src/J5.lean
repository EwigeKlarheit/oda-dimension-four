import J4

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

structure Side (S : Smooth V I) (z : L4) (u : I → ℝ) (p : L4 →+ ℤ) where
  x : ℝ
  y : ℝ
  v : I → ℝ
  w : I → ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y
  hu : ∀ i, 0 ≤ u i
  hv : ∀ i, 0 ≤ v i
  hw : ∀ i, 0 ≤ w i
  rate : value (S.D z) v = value (S.D z) u + x
  first : 0 < x → ∃ a, S.Trace z p a u 1 ∧ ∀ i, v i = u i + x*(a i:ℝ)
  second : 0 < y → ∃ b, S.Trace z p b v 3 ∧ ∀ i, w i = v i + y*(b i:ℝ)

def Side.loss (A : S.Side z u p) := 7*A.x+3*A.y

variable [Nonempty V] (S)
theorem side {q : R4 →ₗ[ℝ] ℝ} {T : ℝ} (hp : ∃ k, p z = 2*k+1)
    (h : tilted (V:=V) z q p T 0 0) :
    ∃ A : S.Side z (S.prices q z) p, 9*T ≤ 2*linecost (V:=V) z q p T -
      2 * value (S.D z) (S.prices q z) + A.loss := by
  obtain ⟨l,hl⟩ := tilt_exists (V:=V) z q p T 2 h.1.2
  obtain ⟨r,hr⟩ := tilt_exists (V:=V) z q p T 4 h.1.2
  obtain ⟨t,ht⟩ := tilt_exists (V:=V) z q p T 6 h.1.2
  obtain ⟨h₀,eq₀,act₀⟩ := S.seek (j:=0) hp (l:=0) (r:=l) (u:=q) (T:=T) (by simpa using h) (by simpa using hl)
  obtain ⟨h₁,eq₁,act₁⟩ := S.seek (j:=1) hp (l:=l) (r:=r) (u:=q) (T:=T)
    (by norm_num;exact hl) (by norm_num;exact hr)
  obtain ⟨h₂,eq₂,_⟩ := S.seek (j:=2) hp (l:=r) (r:=t) (u:=q) (T:=T)
    (by norm_num;exact hr) (by norm_num;exact ht)
  norm_num [linecost] at eq₀ eq₁ eq₂ act₀ act₁
  let A : S.Side z (S.prices q z) p :=
    ⟨l,r-l,S.prices (q+l • extend p) z,S.prices (q+r • extend p) z,h₀,sub_nonneg.mpr h₁,
      S.prices_nonneg _ _,S.prices_nonneg _ _,S.prices_nonneg _ _,
      by rw [prices_value,prices_value];exact eq₀,act₀,fun h => act₁ (sub_pos.mp h)⟩
  refine ⟨A,?_⟩
  have h₃ := ht.2 T (Set.right_mem_Icc.mpr h.1.2)
  rw [prices_value]
  unfold linecost at h₃ ⊢
  change _ ≤ _ + (7*l+3*(r-l))
  linarith [ht.1.2,h.1.2]

end Oda.Concrete.Smooth

