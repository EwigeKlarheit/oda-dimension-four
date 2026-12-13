import L20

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

def Upside (S:Smooth V I) (i g:I) := ∀x:L4,S.sl g x=1-S.sl i x
namespace Board
variable (M : S.Board v i j h k)
include M

theorem one_lid (R:S.Outside z i) (ht:¬S.Tall i) :
    ∃g:I, S.Upside i g ∧ ∃ w:V,w.val=S.firstSite v i ∧ S.Board w g j h k := by
  obtain ⟨w,n,g,hn,N,hi,hg,hs,he⟩:=M.switch.next_j
  have bound (u:V) : S.level i u≤1 := by by_contra! hn;exact ht ⟨u,by omega⟩
  have hl : n=1:=by have := bound w;omega
  subst hl
  rw [one_smul] at he
  let a:=S.speed v (S.row g) j
  let b:=S.speed v (S.row g) h
  let c:=S.speed v (S.row g) k
  have E (x:L4) : S.sl g x=1-S.sl i x+a*S.sl j x+b*S.sl h x+c*S.sl k x:=by
    rw [M.row_sl,hg,hs];unfold a b c;ring
  have below (l:I) (hl:S.level l w=0) : S.sl i (S.firstSite w l)≤1 :=by
    obtain ⟨u,m,hm,hu⟩:=S.edge_exists w l ((S.level_zero _ _).mp hl)
    have hh:=bound u
    change S.sl i u.val≤1 at hh
    rw [hu,S.sl_shift,show S.sl i w=1 from hi] at hh
    rw [firstSite,S.sl_add,show S.sl i w=1 from hi]
    have := nonneg_of_mul_nonneg_right (show 0≤m*S.row i (S.step w l) by omega) (show 0<m by omega)
    omega
  have ha:a≤0:=by
    have he:=E (S.firstSite w j)
    rw [S.first_kept N.j0 N.ij.symm,S.first_main N.i0,S.first_kept N.h0 N.ih.symm,
        S.first_kept N.k0 N.ik.symm,mul_one,mul_zero,mul_zero] at he
    have := below j N.i0;omega
  have hb:b≤0:=by
    have he:=E (S.firstSite w h)
    rw [S.first_kept N.j0 N.jh,S.first_kept N.i0 N.ih,S.first_main N.h0,
        S.first_kept N.k0 N.hk.symm,mul_zero,mul_one,mul_zero] at he
    have := below h N.h0;omega
  have hc:c≤0:=by
    have he:=E (S.firstSite w k)
    rw [S.first_kept N.j0 N.jk,S.first_kept N.i0 N.ik,S.first_kept N.h0 N.hk,
        S.first_main N.k0,mul_zero,mul_zero,mul_one] at he
    have := below k N.k0;omega
  obtain ⟨A,B,C⟩:=M.walls R
  have e:= E (z-0)
  simp only [sl_sub,R.one] at e
  have h₁: -1≤a*S.D z j+b*S.D z h+c*S.D z k:=by linarith only [e,E 0,R.nonneg g]
  have h₂: a=0 ∧ b=0 ∧ c=0:=by
    have :=mul_le_mul_of_nonpos_left A ha
    have :=mul_le_mul_of_nonpos_left B hb
    have :=mul_le_mul_of_nonpos_left C hc
    omega
  refine ⟨g,fun x=>by rw [E,h₂.1,h₂.2.1,h₂.2.2];ring,w,he,N.switch⟩

end Board

end Oda.Concrete.Smooth

