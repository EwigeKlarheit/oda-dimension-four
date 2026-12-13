import Weak

/-! The rank-three bound requires no agreement across adjacent cones.
Only the starting price of an active slope-one segment matters. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall

structure Slow (G : ℝ → ℝ) : Prop where
  cont : Continuous G
  nn : ∀ t, 0 ≤ G t
  active : ∀ q, ∃ k : ℤ, (∀ t, G q + (2*(k:ℝ)+1)*(t-q) ≤ G t) ∧
    ∀ x y, G q + (2*(k:ℝ)+1)*(x-q) = G x →
           G q + (2*(k:ℝ)+1)*(y-q) = G y → k = 0 → 2*(y-x) ≤ G x

variable {G : ℝ → ℝ} {T x y : ℝ}

theorem short (L : Slow G) (j : ℤ) (hx : x ∈ Set.Icc 0 T)
    (hy : y ∈ Set.Icc 0 T)
    (hm : ∀ t ∈ Set.Icc 0 T, G x - 2*(j:ℝ)*x ≤ G t - 2*(j:ℝ)*t)
    (hn : ∀ t ∈ Set.Icc 0 T, G y - (2*(j:ℝ)+2)*y ≤ G t - (2*(j:ℝ)+2)*t) :
    x ≤ y ∧ G y = G x + (2*(j:ℝ)+1)*(y-x) ∧
      (j = 0 → 2*(y-x) ≤ G x) := by
  have hxy : x ≤ y := by linarith [hm y hy,hn x hx]
  refine ⟨hxy, ?_⟩
  rcases hxy.eq_or_lt with rfl|h
  · exact ⟨by simp,fun _ => by simpa using L.nn x⟩
  have hi : Set.Ioo x y ⊆ Set.Icc 0 T :=
    fun _ ht => ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩
  obtain ⟨q,hq⟩ := Set.nonempty_Ioo.mpr h
  obtain ⟨k,hk,ha⟩ := L.active q
  have hkj := slope (hm q (hi hq)) (hn q (hi hq)) hq hk
  subst k
  let f := fun t => G q + (2*(j:ℝ)+1)*(t-q)
  have he : Set.Icc x y ⊆ {t | f t = G t} := by
    rw [← closure_Ioo h.ne]
    apply closure_minimal _ (isClosed_eq (by dsimp [f]; fun_prop) L.cont)
    intro t ht
    obtain ⟨l,hl,_⟩ := L.active t
    have hlj := slope (hm t (hi ht)) (hn t (hi ht)) ht hl
    subst l
    change G q + (2*(j:ℝ)+1)*(t-q) = G t
    linarith [hk t,hl q]
  have hl : G q + (2*(j:ℝ)+1)*(x-q) = G x := he (Set.left_mem_Icc.mpr h.le)
  have hr : G q + (2*(j:ℝ)+1)*(y-q) = G y := he (Set.right_mem_Icc.mpr h.le)
  exact ⟨by linarith,ha x y hl hr⟩

theorem rise (L : Slow G) (ht : 0 ≤ T)
    (hm : ∀ t ∈ Set.Icc 0 T, G 0 ≤ G t) : 3*T ≤ G T := by
  have ne := Set.nonempty_Icc.mpr ht
  obtain ⟨x,hx,h₂⟩ := isCompact_Icc.exists_isMinOn ne
    (L.cont.sub (continuous_const.mul continuous_id : Continuous (fun t : ℝ => 2*t))).continuousOn
  obtain ⟨y,hy,h₄⟩ := isCompact_Icc.exists_isMinOn ne
    (L.cont.sub (continuous_const.mul continuous_id : Continuous (fun t : ℝ => 4*t))).continuousOn
  have m₂ : ∀ t ∈ Set.Icc 0 T, G x - 2*x ≤ G t - 2*t := fun _ h => h₂ h
  have m₄ : ∀ t ∈ Set.Icc 0 T, G y - 4*y ≤ G t - 4*t := fun _ h => h₄ h
  obtain ⟨_,e₁,p⟩ := short L 0 (Set.left_mem_Icc.mpr ht) hx
    (by simpa using hm) (by simpa using m₂)
  obtain ⟨_,e₂,_⟩ := short L 1 hx hy
    (by simpa using m₂) (by intro t h; push_cast; linarith [m₄ t h])
  norm_num at p e₁ e₂
  linarith [m₄ T (Set.right_mem_Icc.mpr ht),hy.2]


theorem slow_endpoint {V X : Type*} [Fintype V] [Nonempty V]
    [AddCommGroup X] [Module ℝ X] {Y : V → X} {f : X →ₗ[ℝ] ℝ}
    (neg : ∀ u, Slow (fun t : ℝ => width Y (u + t • -f)))
    (pos : ∀ u, Slow (fun t : ℝ => width Y (u + t • f)))
    (u : X →ₗ[ℝ] ℝ) : 3 ≤ width Y u + width Y (u+f) := by
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (cont_line Y u f).continuousOn
  have hm : ∀ t ∈ Set.Icc (0:ℝ) 1, width Y (u + q • f) ≤ width Y (u + t • f) :=
    fun _ ht => hmin ht
  have h₁ := neg (u+q • f)
  have h₂ := pos (u+q • f)
  have hl := rise h₁ hq.1 (by
    intro t ht
    rw [zero_smul,add_zero,smul_neg,add_assoc,← sub_eq_add_neg,← sub_smul q t f]
    exact hm (q-t) ⟨by linarith [ht.2],by linarith [ht.1,hq.2]⟩)
  have hr := rise h₂ (sub_nonneg.mpr hq.2) (by
    intro t ht
    simp only [zero_smul,add_zero,add_assoc,← add_smul]
    exact hm (q+t) ⟨by linarith [ht.1,hq.1],by linarith [ht.2]⟩)
  simp only [smul_neg,add_neg_cancel_right] at hl
  rw [add_assoc,← add_smul,add_sub_cancel,one_smul] at hr
  linarith


end Oda.Parity.Wall

