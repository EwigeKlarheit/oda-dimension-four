import K40

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def sites (S : Smooth V I) (i j : I) (t s : ℤ) := (S.plank_fin i j t s).toFinset

omit [Fintype I] in
theorem sites_iff : x ∈ S.sites i j t s ↔ x ∈ S.plank i j t s :=
  (S.plank_fin i j t s).mem_toFinset

def scope (S : Smooth V I) (i j : I) (t s : ℤ) : Finset ℤ := by
  classical
  exact insert 0 (insert 1 (Finset.univ.biUnion (fun h =>
    (S.sites i j t s).biUnion fun x => (S.sites i j t s).image fun y =>
      S.sl h x - S.sl h y)))

theorem scope_zero (S : Smooth V I) (i j : I) (t s : ℤ) : 0 ∈ S.scope i j t s := by
  simp [scope]

theorem scope_one (S : Smooth V I) (i j : I) (t s : ℤ) : 1 ∈ S.scope i j t s := by
  simp [scope]

theorem scope_diff (h : I) (hx : x ∈ S.plank i j t s) (hy : y ∈ S.plank i j t s) :
    S.sl h x - S.sl h y ∈ S.scope i j t s := by
  unfold scope
  apply Finset.mem_insert_of_mem;apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨h,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨x,sites_iff.mpr hx,Finset.mem_image.mpr ⟨y,sites_iff.mpr hy,rfl⟩⟩⟩

def Lowest (S : Smooth V I) (i j h k : I) (t s a b : ℤ) (x : L4) :=
  x ∈ S.plank i j t s ∧ ∀ y ∈ S.plank i j t s,
    a*S.sl h x+b*S.sl k x ≤ a*S.sl h y+b*S.sl k y

def Tile (S : Smooth V I) (i j : I) (t s : ℤ) :=
  {a : S.Corner i j × ↥(S.scope i j t s) × ↥(S.scope i j t s) × ↥(S.sites i j t s) //
    0≤a.2.1.val ∧ 0≤a.2.2.1.val ∧ 0<a.2.1.val+a.2.2.1.val ∧
    S.Lowest i j a.1.val.1 a.1.val.2 t s a.2.1.val a.2.2.1.val a.2.2.2.val}

instance : Fintype (S.Tile i j t s) := by
  classical
  unfold Tile
  infer_instance

end Oda.Concrete.Smooth

