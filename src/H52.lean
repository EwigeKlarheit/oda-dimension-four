import H51

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

variable [Fintype I] (W U : S.Walls z)

theorem distract (g : I) (v : V) (hw : S.row W.a v = S.height W.a)
    (hg : S.row g v = S.height g)
    (hs : ∃ d, W.f d = 0 ∧ U.f d = 1 ∧ S.normal g d = 0) :
    ∃ w : V, S.row W.a w = S.height W.a ∧ S.row g w = S.height g ∧
      S.level U.a w ≠ S.level U.a v := by
  obtain ⟨d,hd,hu,hd'⟩ := hs
  by_contra! h
  have hn (i : I) : U.f (-S.normal i d • embed (S.step v i)) = 0 := by
    by_cases h₁ : i = W.a
    · rw [h₁,show S.normal W.a d = 0 from hd,neg_zero,zero_smul,map_zero]
    by_cases h₂ : i = g
    · rw [h₂,hd',neg_zero,zero_smul,map_zero]
    by_cases h₃ : S.row i v = S.height i
    · obtain ⟨w,k,hk,he⟩ := S.edge_exists v i h₃
      have eq := h w (S.retained he _ hw (Ne.symm h₁)) (S.retained he _ hg (Ne.symm h₂))
      unfold level at eq
      rw [he,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at eq
      have hz : k * S.row U.a (S.step v i) = 0 := by omega
      have h₀ : U.p (S.step v i) = 0 := (mul_eq_zero.mp hz).resolve_left (by omega)
      rw [map_smul,at_vec,h₀,Int.cast_zero,smul_zero]
    simp [step,h₃]
  rw [S.expansion v d,map_sum,Finset.sum_eq_zero (fun i _ => hn i)] at hu
  exact zero_ne_one hu

def ThinBand (g : I) :=
  ∀ v : V, S.row g v = S.height g →
    2 ≤ S.level W.a v + S.level U.a v ∧ S.level W.a v + S.level U.a v ≤ 3

omit [Fintype I] in
theorem ThinBand.swap {g : I} (hs : W.ThinBand U g) : U.ThinBand W g := by
  intro v hv;rw [add_comm];exact hs v hv

theorem no_corner {g : I} (hs : W.ThinBand U g)
    (h₁ : g ≠ W.a) (h₂ : U.b ≠ W.a)
    (v : V) (hg : S.row g v = S.height g) (hw : S.level W.a v = 0)
    (hu : S.level U.a v = 3) : False := by
  have h₀ := (S.level_zero _ _).mp hw
  have hu' := (S.level_zero U.b v).mp (by have := U.depth v;omega)
  obtain ⟨w,k,hk,he⟩ := S.edge_exists v W.a h₀
  have hw' : S.level W.a w = k := by
    rw [level,he,map_add,map_zsmul,int_at S h₀,zsmul_eq_mul,Int.cast_id,h₀];ring
  have hv' := (S.level_zero _ _).mpr (S.retained he _ hu' h₂)
  have hh := hs w (S.retained he _ hg h₁)
  have := U.depth w
  omega

end Oda.Concrete.Smooth.Walls

