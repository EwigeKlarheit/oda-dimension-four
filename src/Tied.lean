import Inside

/-! The whole depth-two case follows, including all tied minima. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} (S : Smooth V I)

theorem two_plane (a b : I) (x : R4) (hx : S.adj x) (ha : S.tight x a) (hb : S.tight x b) :
    x ∈ convexHull ℝ (embed '' S.slice2 a b) := by
  refine S.adj_cover (convex_convexHull ℝ _) a b ?_ x hx ha hb
  intro y hy hc ha hb
  by_cases hl : ∃ v : L4, embed v = y
  · obtain ⟨v,rfl⟩ := hl
    refine subset_convexHull ℝ _ ⟨v,⟨one_site.mpr ?_,ha,hb⟩,rfl⟩
    exact (S.exact_hull _).mpr (fun r => (hy r).trans (sub_le_self _ zero_le_one))
  obtain ⟨B⟩ := S.frame hc
  obtain ⟨C⟩ := B.classify hy hl
  exact C.pair hy ha hb

theorem d2_tied : S.tied_wide_layer := by
  rintro z _ hd ⟨i,j,hi,hj,hn⟩ hw
  let x := (1/2:ℝ) • embed z
  have hx (k) : S.normal k x = (S.height k:ℝ) - S.D z k / 2 := by
    unfold x
    rw [map_smul,smul_eq_mul,normal,extend_at,D]
    push_cast
    ring
  have ha : S.adj x := by
    intro k
    have h : (2:ℝ) ≤ S.D z k := by exact_mod_cast hd k
    linarith [hx k]
  have ht (k) (hk : S.D z k = 2) : S.tight x k := by rw [tight,hx,hk];norm_num
  apply S.polygon i j (S.onto hd hw i j hi hj hn) x (S.two_plane i j x ha (ht i hi) (ht j hj))
  rw [show x = (1/2:ℝ) • embed z from rfl,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]

theorem idp_iff_two : IDP V ↔ (∀ i, (S.facet i).chart.mixed) ∧ S.layer 3 := by
  rw [S.idp_iff_tied]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,S.d2_tied,h.2⟩⟩

end Oda.Concrete.Smooth
