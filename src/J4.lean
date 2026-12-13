import J3

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable [Nonempty V] (S)

def linecost (z : L4) (u : R4 →ₗ[ℝ] ℝ) (p : L4 →+ ℤ) (t : ℝ) :=
  width (Y (V:=V) z) (u+t • extend p)

def tilted (z : L4) (u : R4 →ₗ[ℝ] ℝ) (p : L4 →+ ℤ) (T a t : ℝ) :=
  t ∈ Set.Icc 0 T ∧ ∀ r ∈ Set.Icc 0 T,
    linecost (V:=V) z u p t - a*t ≤ linecost (V:=V) z u p r - a*r

theorem tilt_exists (z : L4) (u : R4 →ₗ[ℝ] ℝ) (p : L4 →+ ℤ) (T a : ℝ) (ht : 0 ≤ T) :
    ∃ t, tilted (V:=V) z u p T a t := by
  obtain ⟨t,h,h'⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ht)
    ((cont_line (Y (V:=V) z) u (extend p)).sub
      (continuous_const.mul continuous_id : Continuous (fun t : ℝ => a*t))).continuousOn
  exact ⟨t,h,fun _ h => h' h⟩

theorem seek {u : R4 →ₗ[ℝ] ℝ} {T l r : ℝ} {j : ℤ} (hp : ∃ k, p z = 2*k+1)
    (h₀ : tilted (V:=V) z u p T (2*(j:ℝ)) l)
    (h₁ : tilted (V:=V) z u p T (2*(j:ℝ)+2) r) :
    l ≤ r ∧ linecost (V:=V) z u p r = linecost (V:=V) z u p l + (2*(j:ℝ)+1)*(r-l) ∧
    (l < r → ∃ a, S.Trace z p a (S.prices (u+l • extend p) z) (2*j+1) ∧ ∀ i,
      S.prices (u+r • extend p) z i = S.prices (u+l • extend p) z i + (r-l)*(a i:ℝ)) := by
  let G := linecost (V:=V) z u p
  obtain ⟨_,L⟩ := support_line (S.chart z) u (show standard.oddOn z (extend p) from ⟨p,hp,rfl⟩)
  obtain ⟨hle,he,_⟩ := segment L j h₀.1 h₁.1 h₀.2 h₁.2
  refine ⟨hle,he,?_⟩
  intro hl
  obtain ⟨m,hm⟩ := Set.nonempty_Ioo.mpr hl
  have hm' : m ∈ Set.Icc 0 T := ⟨h₀.1.1.trans hm.1.le,hm.2.le.trans h₁.1.2⟩
  obtain ⟨q,hq⟩ := width_at (Y (V:=V) z) (u+m • extend p)
  obtain ⟨k,hk⟩ : ∃ k : ℤ, extend p (Y z q) = 2*(k:ℝ)+1 := by
    obtain ⟨k,hk⟩ := hp
    refine ⟨p q-k-1,?_⟩
    simp only [Y,doubled,map_sub,map_add,extend_at,hk];push_cast;ring
  have act (t : ℝ) : G m + (2*(k:ℝ)+1)*(t-m) = (u+t • extend p) (Y z q) := by
    change width _ _ + _ = _
    rw [← hq];simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hk];ring
  have ha (t : ℝ) : G m + (2*(k:ℝ)+1)*(t-m) ≤ G t := (act t).le.trans (width_le _ _ _)
  have hj := slope (G:=G) (h₀.2 m hm') (h₁.2 m hm') hm ha
  subst k
  have hfull (t : ℝ) (ht : t ∈ Set.Icc 0 T) (hmt : t ∈ Set.Ioo l r) :
      G t + (2*(j:ℝ)+1)*(m-t) ≤ G m := by
    obtain ⟨n,hn,_⟩ := L.active t
    have hh := slope (G:=G) (h₀.2 t ht) (h₁.2 t ht) hmt hn
    subst n;exact hn m
  have mid : G m = G l + (2*(j:ℝ)+1)*(m-l) := by
    have hcl : Set.Icc l r ⊆ {t | G t + (2*(j:ℝ)+1)*(m-t) ≤ G m} := by
      rw [← closure_Ioo hl.ne]
      have hG : Continuous G := L.cont
      apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
      intro t ht
      exact hfull t ⟨h₀.1.1.trans ht.1.le,ht.2.le.trans h₁.1.2⟩ ht
    have hg : G l + (2*(j:ℝ)+1)*(m-l) ≤ G m := hcl (Set.left_mem_Icc.mpr hle)
    linarith [ha l]
  apply S.trace_of u z q (by push_cast;exact hk)
  · rw [←act];change _ = G l;linarith
  rw [←act];change _ = G r;change G r = G l + _ at he;linarith

end Oda.Concrete.Smooth

