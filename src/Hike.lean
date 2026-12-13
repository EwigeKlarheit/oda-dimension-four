import Combine

/-! On a ray from a support minimum, isolate exactly the initial
slope-one segment. Unlike Slow, expose a witness rather than imposing
a charge on that segment before both sides are known. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall

structure Hike (G : ℝ → ℝ) (R : ℝ → ℝ → Prop) : Prop where
  cont : Continuous G
  active : ∀ q, ∃ k : ℤ, (∀ t, G q + (2*(k:ℝ)+1)*(t-q) ≤ G t) ∧
    ∀ x y, G q + (2*(k:ℝ)+1)*(x-q) = G x →
           G q + (2*(k:ℝ)+1)*(y-q) = G y → k = 0 → R x y

variable {G : ℝ → ℝ} {R : ℝ → ℝ → Prop} {T x y : ℝ}

theorem length_hike (L : Hike G R) (j : ℤ) (hx : x ∈ Set.Icc 0 T)
    (hy : y ∈ Set.Icc 0 T)
    (hm : ∀ t ∈ Set.Icc 0 T, G x - 2*(j:ℝ)*x ≤ G t - 2*(j:ℝ)*t)
    (hn : ∀ t ∈ Set.Icc 0 T, G y - (2*(j:ℝ)+2)*y ≤ G t - (2*(j:ℝ)+2)*t) :
    x ≤ y ∧ G y = G x + (2*(j:ℝ)+1)*(y-x) ∧
      (j = 0 → x = y ∨ x < y ∧ R x y) := by
  have hxy : x ≤ y := by linarith [hm y hy,hn x hx]
  refine ⟨hxy, ?_⟩
  rcases hxy.eq_or_lt with rfl|h
  · exact ⟨by simp,fun _ => Or.inl rfl⟩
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
  exact ⟨by linarith,fun hj => Or.inr ⟨h,ha x y hl hr hj⟩⟩

theorem budget_hike (L : Hike G R) (ht : 0 ≤ T)
    (hm : ∀ t ∈ Set.Icc 0 T, G 0 ≤ G t) : ∃ x, G 0 + 3*T ≤ G T + 2*x ∧ (x = 0 ∨ 0 < x ∧ R 0 x) := by
  have ne := Set.nonempty_Icc.mpr ht
  obtain ⟨x,hx,h₂⟩ := isCompact_Icc.exists_isMinOn ne
    (L.cont.sub (continuous_const.mul continuous_id : Continuous (fun t : ℝ => 2*t))).continuousOn
  obtain ⟨y,hy,h₄⟩ := isCompact_Icc.exists_isMinOn ne
    (L.cont.sub (continuous_const.mul continuous_id : Continuous (fun t : ℝ => 4*t))).continuousOn
  have m₂ : ∀ t ∈ Set.Icc 0 T, G x - 2*x ≤ G t - 2*t := fun _ h => h₂ h
  have m₄ : ∀ t ∈ Set.Icc 0 T, G y - 4*y ≤ G t - 4*t := fun _ h => h₄ h
  obtain ⟨_,e₁,p⟩ := length_hike L 0 (Set.left_mem_Icc.mpr ht) hx
    (by simpa using hm) (by simpa using m₂)
  obtain ⟨_,e₂,_⟩ := length_hike L 1 hx hy
    (by simpa using m₂) (by intro t h; push_cast; linarith [m₄ t h])
  norm_num at p e₁ e₂
  refine ⟨x,?_,?_⟩
  · linarith [m₄ T (Set.right_mem_Icc.mpr ht),hy.2]
  exact p.imp_left Eq.symm


end Oda.Parity.Wall
