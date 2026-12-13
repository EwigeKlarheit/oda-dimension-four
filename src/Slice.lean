import Section
import Integrated

/-! Rank-three parity covering for any primitive even section. The one-unit
padding in doubled coordinates avoids a separate low-dimensional induction:
half a lattice unit of padding adds no lattice points. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Selling Oda.Parity.Selling.Realization OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} (S : Smooth V I) (L : standard.Section)
  {z : L4} {m : ℤ}

def offset (L : standard.Section) (m : ℤ) : L4 := m • L.b top4

theorem translate (he : L.p z = 2*m) :
    z = L.incl (L.coord z) + (offset L m + offset L m) := by
  unfold offset
  rw [← add_smul,← two_mul,← he]
  exact L.decomp _

def cut (i : I) : L.K →ₗ[ℝ] ℝ := (S.normal i).domRestrict L.K
def shifted (i : I) (m : ℤ) : ℝ :=
  S.height i - S.normal i (embed (offset L m)) + (1/2:ℝ)

theorem cut_eval (i : I) (w : K3) :
    S.cut L i (L.small.e w) = S.normal i (embed (L.incl w)) := rfl

theorem cut_depth (he : L.p z = 2*m) (i : I) :
    depth (L.coord z) L.small.e (S.cut L) (fun i => S.shifted L i m) i =
      (S.D z i:ℝ) + 1 := by
  rw [depth,shifted,S.cut_eval,S.D_eq,depth]
  change 2*((S.height i:ℝ) - S.normal i (embed (offset L m)) + 1/2) -
    S.normal i (embed (L.incl (L.coord z))) = 2*(S.height i:ℝ) - S.normal i (embed z) + 1
  have ht := congrArg (fun x => S.normal i (embed x)) (translate L he)
  simp only [map_add] at ht
  linarith

theorem cut_site (w : K3)
    (hi : inside L.small.e (S.cut L) (fun i => S.shifted L i m) w) :
    Site V 1 (L.incl w + offset L m) := by
  apply one_site.mpr
  apply (S.exact_hull _).mpr
  intro i
  have h : S.cut L i (L.small.e w) ≤ S.shifted L i m := hi i
  rw [S.cut_eval,shifted,normal,extend_at,extend_at] at h
  change extend (S.row i) (embed _) ≤ _
  rw [extend_at,map_add]
  by_contra! hh
  have he : S.height i < S.row i (L.incl w) + S.row i (offset L m) := by exact_mod_cast hh
  have he' : (S.height i:ℝ) + 1 ≤
      (S.row i (L.incl w):ℝ) + (S.row i (offset L m):ℝ) := by
    exact_mod_cast (show S.height i + 1 ≤ S.row i (L.incl w) + S.row i (offset L m) by omega)
  linarith

/-- The support tests are in the translated real kernel. Odd integral
rows are tested on the original z, and the witnesses are ordinary vectors. -/
theorem split_kernel [Fintype I] (he : L.p z = 2*m) (hz : Site V 2 z)
    (hs : ∀ f : R4 →ₗ[ℝ] ℝ, standard.oddOn z f →
      ∃ x : R4, standard.ext L.p x = 0 ∧
        (∀ i, |S.normal i x| ≤ S.D z i) ∧ 3 ≤ f x) :
    Split V z := by
  let d := depth (L.coord z) L.small.e (S.cut L) (fun i => S.shifted L i m)
  have hd (i) : 1 ≤ d i := by
    unfold d
    rw [S.cut_depth L he]
    exact le_add_of_nonneg_left (by exact_mod_cast S.nonnegative z hz i)
  have hu (g) (hg : L.small.oddOn (L.coord z) g) :
      ∃ x, (∀ i, |S.cut L i x| ≤ d i) ∧ 3 ≤ g x := by
    obtain ⟨q,hq,rfl⟩ := hg
    obtain ⟨x,hk,hx,hr⟩ := hs _ ⟨q.comp L.coord,hq,rfl⟩
    refine ⟨⟨x,LinearMap.mem_ker.mpr hk⟩,?_,hr⟩
    intro i
    unfold d
    rw [S.cut_depth L he]
    exact le_trans (hx i) (le_add_of_nonneg_right zero_le_one)
  obtain ⟨_,_,_,_,hy,hf,hw,hi⟩ := Wall.finite_selection
    (Coordinates.three standard3) (r := S.cut L) (c := fun _ => 3) (C := 3) hd
      (fun _ _ => le_rfl) hu
  obtain ⟨x,y,hx,hy,hxy⟩ := split_width_three standard3 hy hf hw
    (S.cut L) (fun i => S.shifted L i m) (fun i => zero_le_one.trans (hd i)) hi
  refine ⟨_,_,S.cut_site L x hx,S.cut_site L y hy,?_⟩
  rw [add_add_add_comm,← map_add,hxy]
  exact (translate L he).symm

end Oda.Concrete.Smooth

