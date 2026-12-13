import K83

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem available (hd : ∀ g,3≤S.D z g) : ∃ y,Site V 1 y ∧ S.sl i y=1 ∧ S.sl j y=1 := by
  by_cases hp : S.Pos i j h k 1 1 0 0
  · obtain ⟨y,hy,hi,hj,_⟩ := hp;exact ⟨y,hy,hi,hj⟩
  obtain ⟨g,c,d',y₁,y₂,T⟩ := M.triangle_of_missing hp
  by_cases hc : 0<c
  · obtain ⟨y,hy,hi,hj,_⟩ := T.one_cost (t:=1) (s:=1) zero_le_one zero_le_one (by omega)
    exact ⟨y,hy,hi,hj⟩
  have hd' : 0<d' := by
    by_contra! h'
    have := hd h;have := hd k
    linarith [hd g,hd i,hd j,T.depth z,
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (show 0≤S.D z h by omega),
      mul_nonpos_of_nonpos_of_nonneg h' (show 0≤S.D z k by omega)]
  obtain ⟨y,hy,hi,hj,_⟩ := T.swap.one_cost (t:=1) (s:=1) zero_le_one zero_le_one (by omega)
  exact ⟨y,hy,hi,hj⟩

theorem pair_strict (hd : ∀ g,3≤S.D z g) (hi : S.sl i x=1) (hj : S.sl j x=1)
    (ha : ∀ g,S.brim i j g → 0<S.sl g x) : Site V 1 x := by
  obtain ⟨y,hy,hy',hy''⟩ := M.available hd
  exact base_pair (R:=fun _=>False) ⟨v,M.i0,M.j0⟩ M.ij hi hj
    (fun g hg=>⟨(ha g hg).le,fun e=>(ha g hg).ne e.symm⟩) hy hy' hy'' (fun _ h=>h.elim)

theorem high_strict (hi : S.sl i x=2) (hj : S.sl j x=0)
    (ha : ∀ g,S.brim i j g → 0<S.sl g x)
    (hy : Site V 1 y) (hyi : 2≤S.sl i y) (hyj : S.sl j y=0) : Site V 1 x :=
  base_high (R:=fun _=>False) ⟨v,M.i0,M.j0⟩ hi hj
    (fun g hg=>⟨(ha g hg).le,fun e=>(ha g hg).ne e.symm⟩)
    ⟨y,hy,hyi,fun _ h=> (h.resolve_right id).symm ▸ hyj⟩

end Board

end Oda.Concrete.Smooth

