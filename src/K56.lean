import K55

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

structure Tight (S : Smooth V I) (z : L4) (i j h : I) (m : ℤ) (x : L4) : Prop where
  check : S.Check z i j h m
  real : x ∈ S.plank i j 1 2
  low : ∀ y∈S.plank i j 1 2, S.sl h x ≤ S.sl h y
  room : S.sl h x < S.D z h-m
  deny : ¬S.Price z i j h m

def Stroll (S : Smooth V I) (i j h k : I) (x : L4) :=
  ∃ y∈S.plank i j 1 2, S.sl h y = S.sl h x+1 ∧
    ∀ u∈S.plank i j 1 2, (S.sl h u-S.sl h x)*(S.sl k y-S.sl k x) ≤ S.sl k u-S.sl k x

theorem Check.tight (A : S.Check z i j h m) (M : S.Board v i j h k) (hz : S.Near z i j)
    (hn : ¬ S.Price z i j h m) : ∃ x, S.Tight z i j h m x := by
  obtain ⟨t,s,⟨y,hy,hy₁,hy₂,hy₃,_⟩,hh⟩ := (A.ask k).under M hz (by omega) (by omega) (by omega)
  have hy' : y ∈ S.plank i j 1 2 := ⟨hy,hy₁,hy₂⟩
  obtain ⟨x,hx,hv⟩ := Finset.exists_min_image (S.sites i j 1 2) (S.sl h)
    ⟨y,sites_iff.mpr hy'⟩
  have hu := hv y (sites_iff.mpr hy')
  rw [one_mul,one_mul,zero_mul,zero_mul] at hh
  exact ⟨x,A,sites_iff.mp hx,fun _ hu => hv _ (sites_iff.mpr hu),by omega,hn⟩

theorem Tight.single (A : S.Tight z i j h m x) (hy : y∈S.plank i j 1 2)
    (he : S.sl h y ≤ S.sl h x) : y=x := by
  by_contra hh
  exact A.deny ⟨_,A.room.le,y,hy,x,A.real,hh,he.antisymm (A.low _ hy),rfl⟩

theorem Tight.same (A : S.Tight z i j h m x) (hy : y∈S.plank i j 1 2)
    (hd : d∈S.plank i j 1 2) (he : S.sl h y = S.sl h x+1) (he' : S.sl h d = S.sl h x+1) :
    y=d := by
  by_contra hh
  exact A.deny ⟨_,Int.add_one_le_iff.mpr A.room,y,hy,d,hd,hh,he,he'⟩

end Oda.Concrete.Smooth

