import L11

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

theorem Triangle.cost_oblique (T:S.Triangle v y₁ y₂ i j g h k 1 c d')
    (hc:1≤c) (hd:d'≤0) : S.Oblique z i j h k 1 1 := by
  apply T.base.cheap (T.one_cost (by omega) (by omega) (by omega))
  · intro x hx
    have hy:=(S.sl_iff _).mp hx.1 h
    by_contra! hn
    have H:=T.bound (pos_of_plank _ _ hx)
    rw [show S.sl h x=0 by omega,mul_zero] at H
    linarith only [H,mul_nonpos_of_nonpos_of_nonneg hd ((S.sl_iff _).mp hx.1 k)]
  exact fun _ hx=>(S.sl_iff _).mp hx.1 k
namespace Board
variable (M : S.Board v i j h k)
include M

theorem double_cost (hi:S.D z i=1) (hj:S.D z j=2) (hd:∀l,0≤S.D z l)
    (hh:0<S.D z h) (hk:0<S.D z k) :
    S.Budget z i j h k 1 ∧ S.Oblique z i j h k 1 1 := by
  by_cases H:S.Pos i j h k 1 1 0 0
  · exact ⟨⟨0,0,H,hh.le,hk.le⟩,M.plain H⟩
  obtain ⟨l,c,d',u,w,T⟩:=M.triangle_of_missing H
  rcases le_or_gt 1 c with hc|hc
  · have q:=T.one_cost (t:=1) (s:=1) (by omega) (by omega) (by omega)
    refine ⟨⟨1,0,q,by omega,hk.le⟩,?_⟩
    rcases le_or_gt 1 d' with hk'|hk'
    · exact M.diamond (T.one_cost (by omega) (by omega) (by omega))
        (T.swap.one_cost (by omega) (by omega) (by omega)).swap q
        (T.swap.one_cost (by omega) (by omega) (by omega)).swap hh hk
    exact T.cost_oblique hc (by omega)
  have hd':1≤d':=by
    by_contra! hn
    have he:=T.depth z
    rw [hi,hj] at he
    linarith only [he,hd l, mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) hh.le,
      mul_nonpos_of_nonpos_of_nonneg (show d'≤0 by omega) hk.le]
  exact ⟨⟨0,1,(T.swap.one_cost (by omega) (by omega) (by omega)).swap,hh.le,by omega⟩,
    (T.swap.cost_oblique hd' (by omega)).swap⟩

theorem coast_two (hi:S.D z i=1) (hj:S.D z j=2) (hd:∀l,0≤S.D z l)
    (hc:S.climb j (fun e=>e=i))
    (hh:∀v:V,∀h k,S.Board v i j h k→0<S.D z h) : S.Hit z i j 1 1 := by
  apply M.coast hi (by omega) (fun _ _ _ N=>N.shelf_chord hc)
  intro v h k N
  exact N.double_cost hi hj hd (hh _ _ _ N) (hh _ _ _ N.swap)

end Board

end Oda.Concrete.Smooth

