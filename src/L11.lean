import L10

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem coast_base (hi:S.D z i=1) (hj:S.D z j=s)
    (hd:∀l,0≤S.D z l)
    (hs:∀v:V,∀h k,S.Board v i j h k→S.Pos i j h k 1 s 0 0) :
    S.Hit z i j 0 s := by
  apply M.coast hi (by omega) (fun _ _ _ N=>N.ground)
  intro v h k N
  exact ⟨⟨0,0,hs _ _ _ N,hd h,hd k⟩,N.plain (hs _ _ _ N)⟩

theorem coast_zero (hi:S.D z i=1) (hj:S.D z j=0) (hd:∀l,0≤S.D z l) :
    S.Hit z i j 0 0 :=
  M.coast_base hi hj hd (fun _ _ _ N=>N.unit)

theorem coast_one (hi:S.D z i=1) (hj:S.D z j=1)
    (hd:∀l,0≤S.D z l) (hc:S.climb j (fun e=>e=i)) : S.Hit z i j 1 0 := by
  apply M.coast hi (by omega) (fun _ _ _ N=>N.shelf_chord hc)
  intro v h k N
  exact ⟨⟨0,0,N.unit,hd h,hd k⟩,N.plain N.unit⟩

end Board

end Oda.Concrete.Smooth

