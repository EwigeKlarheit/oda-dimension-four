import K41

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def lineRow (S : Smooth V I) (h k : I) (a b : ℤ) (x : L4) : Row :=
  ⟨a • (-S.row h)+b • (-S.row k),
    a*(S.height h - S.sl h x)+b*(S.height k - S.sl k x)⟩

omit [Fintype I] in
theorem line_s (S : Smooth V I) (h k : I) (a b : ℤ) (x y : L4) :
    (S.lineRow h k a b x).s y=
      a*(S.sl h y-S.sl h x)+b*(S.sl k y-S.sl k x) := by
  simp [lineRow,Row.s,sl];ring

omit [Fintype I] in
theorem line_r (S : Smooth V I) (h k : I) (a b : ℤ) (x : L4) (p : R4) :
    (S.lineRow h k a b x).r p=
      (a:ℝ)*((bank S h).r p-S.sl h x)+(b:ℝ)*((bank S k).r p-S.sl k x) := by
  simp [lineRow,Row.r,bank];ring

def rail (S : Smooth V I) (i j : I) (t s : ℤ) (a : S.Tile i j t s) : Row :=
  S.lineRow a.val.1.val.1 a.val.1.val.2 a.val.2.1.val a.val.2.2.1.val a.val.2.2.2.val

theorem rail_bound (hx : x ∈ S.plank i j t s) (U : S.Tile i j t s) :
    0≤(S.rail i j t s U).s x := by
  have hh := U.property.2.2.2.2 x hx
  rw [rail,line_s];linarith

def Faced (S : Smooth V I) (i j : I) (t s : ℤ) (p : R4) :=
  (bank S i).r p=t ∧ (bank S j).r p=s ∧ ∀ U, 0≤(S.rail i j t s U).r p

namespace Board
variable (M : S.Board v i j h k)
include M

theorem rail_ineq {p : R4} (hp : S.Faced i j t s p)
    (ha : a ∈ S.scope i j t s) (hb : b ∈ S.scope i j t s)
    (ha' : 0≤a) (hb' : 0≤b) (he : 0<a+b) (hl : S.Lowest i j h k t s a b x) :
    0≤ (a:ℝ)*((bank S h).r p-S.sl h x)+(b:ℝ)*((bank S k).r p-S.sl k x) := by
  let U : S.Tile i j t s := ⟨(⟨(h,k),v,M⟩,⟨a,ha⟩,⟨b,hb⟩,⟨x,sites_iff.mpr hl.1⟩),ha',hb',he,hl⟩
  rw [← line_r];exact hp.2.2 U

end Board

end Oda.Concrete.Smooth

