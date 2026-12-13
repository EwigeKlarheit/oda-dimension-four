import Wall

/-! No generic perturbation is needed. Minimizing the two even tilts
G(t)-2t and G(t)-4t identifies the two possible slow pieces exactly,
including endpoint ties, lines contained in walls, and missing pieces. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
variable {I : Type*} [Fintype I]

structure Line (d : I → ℤ) (G : ℝ → ℝ) (c : ℝ → I → ℝ) : Prop where
  cont : Continuous G
  cost : ∀ t, G t = value d (c t)
  nn : ∀ t i, 0 ≤ c t i
  active : ∀ q, ∃ k : ℤ, (∀ t, G q + (2*(k:ℝ)+1)*(t-q) ≤ G t) ∧
    ∀ x y, G q + (2*(k:ℝ)+1)*(x-q) = G x →
           G q + (2*(k:ℝ)+1)*(y-q) = G y →
      ∃ a : I → ℤ, (∀ i, c y i = c x i + (y-x)*(a i:ℝ)) ∧
        (∑ i, d i*a i) = 2*k+1

variable {d : I → ℤ} {G : ℝ → ℝ} {c : ℝ → I → ℝ} {T x y : ℝ}

theorem slope {j k : ℤ} {q : ℝ}
    (hx : G x - 2*(j:ℝ)*x ≤ G q - 2*(j:ℝ)*q)
    (hy : G y - (2*(j:ℝ)+2)*y ≤ G q - (2*(j:ℝ)+2)*q)
    (hq : q ∈ Set.Ioo x y)
    (hk : ∀ t, G q + (2*(k:ℝ)+1)*(t-q) ≤ G t) : k = j := by
  have h₁ : 2*(j:ℝ) ≤ 2*(k:ℝ)+1 := by
    by_contra! hh
    linarith [hk x,mul_pos (sub_pos.mpr hh) (sub_pos.mpr hq.1)]
  have h₂ : 2*(k:ℝ)+1 ≤ 2*(j:ℝ)+2 := by
    by_contra! hh
    linarith [hk y,mul_pos (sub_pos.mpr hh) (sub_pos.mpr hq.2)]
  have : 2*j ≤ 2*k+1 := by exact_mod_cast h₁
  have : 2*k+1 ≤ 2*j+2 := by exact_mod_cast h₂
  omega

theorem segment (L : Line d G c) (j : ℤ) (hx : x ∈ Set.Icc 0 T)
    (hy : y ∈ Set.Icc 0 T)
    (hm : ∀ t ∈ Set.Icc 0 T, G x - 2*(j:ℝ)*x ≤ G t - 2*(j:ℝ)*t)
    (hn : ∀ t ∈ Set.Icc 0 T, G y - (2*(j:ℝ)+2)*y ≤ G t - (2*(j:ℝ)+2)*t) :
    x ≤ y ∧ G y = G x + (2*(j:ℝ)+1)*(y-x) ∧
      Piece d (c x) (c y) (y-x) (2*j+1) := by
  have hxy : x ≤ y := by linarith [hm y hy,hn x hx]
  refine ⟨hxy, ?_⟩
  rcases hxy.eq_or_lt with rfl|h
  · exact ⟨by simp,Or.inl (sub_self _)⟩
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
  exact ⟨by linarith,Or.inr (ha x y hl hr)⟩

theorem growth (L : Line d G c) (hd : ∀ i, 4 ≤ d i) (ht : 0 ≤ T)
    (hm : ∀ t ∈ Set.Icc 0 T, G 0 ≤ G t) : 4*T ≤ G T := by
  have ne := Set.nonempty_Icc.mpr ht
  obtain ⟨x,hx,h₂⟩ := isCompact_Icc.exists_isMinOn ne
    (L.cont.sub (continuous_const.mul continuous_id : Continuous (fun t : ℝ => 2*t))).continuousOn
  obtain ⟨y,hy,h₄⟩ := isCompact_Icc.exists_isMinOn ne
    (L.cont.sub (continuous_const.mul continuous_id : Continuous (fun t : ℝ => 4*t))).continuousOn
  have m₂ : ∀ t ∈ Set.Icc 0 T, G x - 2*x ≤ G t - 2*t := fun _ h => h₂ h
  have m₄ : ∀ t ∈ Set.Icc 0 T, G y - 4*y ≤ G t - 4*t := fun _ h => h₄ h
  obtain ⟨_,e₁,p⟩ := segment L 0 (Set.left_mem_Icc.mpr ht) hx
    (by simpa using hm) (by simpa using m₂)
  obtain ⟨hxy,e₂,q⟩ := segment L 1 hx hy
    (by simpa using m₂) (by intro t h; push_cast; linarith [m₄ t h])
  norm_num at p q e₁ e₂
  have hb := budget hd (L.nn 0) (L.nn x) (L.nn y) hx.1
    (sub_nonneg.mpr hxy) (by rw [← L.cost,← L.cost]; exact e₁) p q
  rw [← L.cost] at hb
  linarith [m₄ T (Set.right_mem_Icc.mpr ht)]

end Oda.Parity.Wall

