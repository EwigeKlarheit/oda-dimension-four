import Fan

/-! The doubled-polytope support function satisfies the wall budget line
axioms. In particular *every* affine segment parallel to an odd row has
sufficient total endpoint support. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Parity.Wall
open Selling
variable {I V X M : Type*} [Fintype I] [Fintype V] [Nonempty V]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup M]
  {G : Selling.Metric M} {A : Realization G X}
  {z : M} {P : V → M} {s : V → I → M} {d : I → ℤ}
  {r : I → X →ₗ[ℝ] ℝ} {f : X →ₗ[ℝ] ℝ}

theorem cont_line (v : V → X) (u f : X →ₗ[ℝ] ℝ) :
    Continuous (fun t : ℝ => width v (u + t • f)) := by
  classical
  let g := fun (i : V) (t : ℝ) => u (v i) + t * f (v i)
  have hc (i) : Continuous (g i) := by dsimp [g]; fun_prop
  have hs : ∀ S : Finset V, ∀ h : S.Nonempty,
      Continuous (fun t => S.sup' h (fun i => g i t)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S _ ih =>
      intro h
      by_cases h' : S.Nonempty
      · simp_rw [Finset.sup'_insert h']
        exact (hc i).max (ih h')
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h'
        simpa using hc i
  exact hs Finset.univ Finset.univ_nonempty

variable (C : Chart A.e z P s r d)
include C

theorem support_line (u : X →ₗ[ℝ] ℝ) (hf : A.oddOn z f) :
    ∃ c, Line d (fun t : ℝ => width (doubled A.e z P) (u + t • f)) c := by
  obtain ⟨p,⟨l,hl⟩,rfl⟩ := hf
  let Y := doubled A.e z P
  let U := fun t : ℝ => u + t • A.ext p
  choose m hm using fun t => width_at Y (U t)
  let c := fun t => coord A.e s (m t) (U t)
  refine ⟨c,cont_line _ _ _,?_,?_,?_⟩
  · intro t
    exact (hm t).symm.trans (vertex_cost C _ _)
  · intro t
    exact coord_nonneg C (hm t).symm
  intro q
  let v := m q
  let k := p (P v) - l - 1
  have he : A.ext p (Y v) = (2*(k:ℝ)+1) := by
    simp only [Y,doubled,map_sub,map_add,A.row,hl,k]
    push_cast
    ring
  have ha (t : ℝ) : width Y (U q) + (2*(k:ℝ)+1)*(t-q) = U t (Y v) := by
    rw [← hm q]
    change U q (Y v) + _ = U t (Y v)
    simp only [U,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,he]
    ring
  refine ⟨k,fun t => (ha t).le.trans (width_le Y (U t) v),?_⟩
  intro x y hx hy
  have cx : c x = coord A.e s v (U x) :=
    coord_agree C (hm x).symm (hx.symm.trans (ha x))
  have cy : c y = coord A.e s v (U y) :=
    coord_agree C (hm y).symm (hy.symm.trans (ha y))
  refine ⟨fun i => -p (s v i),?_,?_⟩
  · intro i
    rw [cx,cy]
    simp only [U,coord,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,A.row,Int.cast_neg]
    ring
  · have hc := (vertex_cost C v (A.ext p)).symm.trans he
    simp only [value,coord,A.row] at hc
    exact_mod_cast hc

theorem endpoint (hd : ∀ i, 4 ≤ d i)
    (u : X →ₗ[ℝ] ℝ) (hf : A.oddOn z f) :
    4 ≤ width (doubled A.e z P) u + width (doubled A.e z P) (u+f) := by
  let Y := doubled A.e z P
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (cont_line Y u f).continuousOn
  have hm : ∀ t ∈ Set.Icc (0:ℝ) 1, width Y (u + q • f) ≤ width Y (u + t • f) :=
    fun _ ht => hmin ht
  have hn : A.oddOn z (-f) := by
    obtain ⟨p,⟨a,ha⟩,rfl⟩ := hf
    refine ⟨-p,⟨-a-1,?_⟩,(map_neg A.ext p).symm⟩
    rw [AddMonoidHom.neg_apply,ha]
    ring
  obtain ⟨_,h₁⟩ := support_line C (u+q • f) hn
  obtain ⟨_,h₂⟩ := support_line C (u+q • f) hf
  have hl := growth h₁ hd hq.1 (by
    intro t ht
    rw [zero_smul,add_zero,smul_neg,add_assoc,← sub_eq_add_neg,← sub_smul q t f]
    exact hm (q-t) ⟨by linarith [ht.2],by linarith [ht.1,hq.2]⟩)
  have hr := growth h₂ hd (sub_nonneg.mpr hq.2) (by
    intro t ht
    simp only [zero_smul,add_zero,add_assoc,← add_smul]
    exact hm (q+t) ⟨by linarith [ht.1,hq.1],by linarith [ht.2]⟩)
  simp only [smul_neg,add_neg_cancel_right] at hl
  rw [add_assoc,← add_smul,add_sub_cancel,one_smul] at hr
  linarith

end Oda.Parity.Wall

