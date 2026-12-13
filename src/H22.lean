import H21

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
namespace Mount
variable {P : Pad} {B : I → Row} {i : I} {e : L4} (M : P.Mount B i e)

theorem other (hw : P.wheel B) : P.holds B (M.x+M.d) := by
  obtain ⟨f,⟨N⟩,_⟩ := hw M.k
  have ex : ∃ y, P.holds B y ∧ 0 < (B i).s y ∧ (B M.k).s y = 0 := by
    by_contra! h
    have allx (y : L4) (hy : P.holds B y) (hk : (B M.k).s y = 0) : embed y = embed M.x :=
      M.fixed hy.1 ((hy.2 _).eq_of_not_lt (fun h' => h y hy h' hk)).symm hk
    have h₀ := allx _ N.hx N.tight
    have h₁ := allx _ N.hx' (by rw [Row.add,N.tight,N.ee,zero_add])
    rw [map_add,h₀] at h₁
    exact (e_ne N.nonzero) (add_left_cancel (h₁.trans (add_zero _).symm))
  obtain ⟨y,hy,hi,hk⟩ := ex
  have ht : (1:ℝ) ≤ (B i).s y := by exact_mod_cast (show 1 ≤ (B i).s y by omega)
  refine P.edge B M.hx hy (inv_nonneg.mpr (by linarith : (0:ℝ) ≤ (B i).s y))
    (inv_le_one_of_one_le₀ ht) ?_
  have hc := M.coords (P.diff hy.1 M.hx.1)
  simp only [Row.diff_real,Row.at_int,M.tight,M.join,hk,Int.cast_zero,sub_zero,
    zero_smul,add_zero] at hc
  rw [map_sub,hc,inv_smul_smul₀ (by linarith)]

theorem inside_corner (hw : P.wheel B) {J : Type*} (C : J → Row)
    (full : ∀ y, P.holds B y → P.holds C y) (h : ∃ y, P.site y ∧ (∀ k, 0 < (B k).s y) ∧ ∀ j, 0 < (C j).s y) :
    P.site (M.x+M.d+e) ∧ ∀ j, 0 < (C j).s (M.x+M.d+e) := by
  obtain ⟨y,hys,hy,hy'⟩ := h
  refine ⟨P.add_axis ((M.other hw).1) M.inside |> fun hv => by
    unfold site;rw [map_add];exact hv,?_⟩
  intro j
  rw [Row.add,Row.add]
  have h₀ := (full _ M.hx).2 j
  have h₁ := (full _ (M.other hw)).2 j
  have h₂ := (full _ M.hx').2 j
  rw [Row.add] at h₁ h₂
  have hc := congrArg (extend (C j).n) (M.coords (P.diff hys M.hx.1))
  simp only [Row.diff_real,Row.at_int,M.tight,M.join,Int.cast_zero,sub_zero,map_add,
    map_smul,smul_eq_mul,extend_at] at hc
  have he : (C j).s y - (C j).s M.x = (B i).s y * (C j).n M.d +
      (B M.k).s y * (C j).n e := by exact_mod_cast hc
  have := hy' j
  by_contra! h'
  have := mul_le_mul_of_nonpos_right (show 1 ≤ (B i).s y by exact hy i) (show (C j).n M.d ≤ 0 by omega)
  have := mul_le_mul_of_nonpos_right (show 1 ≤ (B M.k).s y by exact hy M.k) (show (C j).n e ≤ 0 by omega)
  omega
end Mount
end Pad

end Oda.Concrete.Planar

