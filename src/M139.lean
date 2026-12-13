import M138

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}


omit [Fintype I] in
theorem sits_two (hd:∀l,0≤S.D z l): Site V 2 z:=by
  refine ⟨(2:ℝ)⁻¹ • embed z, (S.exact_hull _).mpr ?_,?_⟩
  · intro l
    rw [map_smul,smul_eq_mul,extend_at]
    have ht : (0:ℝ)≤2*S.height l-S.row l z:=by exact_mod_cast (hd l)
    linarith
  change ((2:ℕ):ℝ) • ((2:ℝ)⁻¹ • embed z) = embed z
  rw[smul_smul];norm_num

theorem shallow_face (hd:∀l,0≤S.D z l) (hi:S.D z i=0) (hj:S.D z j=1):S.Flank j i:=by
  obtain ⟨v,hv,hr⟩:=S.base_top i (S.row j)
  obtain ⟨a,b,c,M⟩:=single_board hv
  have aux(l:I)(hl:S.level l v=0):S.sl l (z-v.val)=S.D z l:=by
    rw[S.sl_sub,show S.sl l v.val=0 from hl,sub_zero]
  have hm:=M.loss (S.row j) (z-v.val)
  rw[aux i hv,aux a M.j0,aux b M.h0,aux c M.k0,hi,mul_zero,map_sub] at hm
  have h₁:=mul_nonneg (hr a M.ij.symm) (hd a)
  have h₂:=mul_nonneg (hr b M.ih.symm) (hd b)
  have h₃:=mul_nonneg (hr c M.ik.symm) (hd c)
  refine ⟨by intro h;subst j;omega,v,?_,hv⟩
  have hh:=S.on_vertex j v
  unfold D at hj;unfold level
  omega

theorem split_boundary (hd:∀l,0≤S.D z l) (hi:S.D z i=0):Split V z:=by
  by_cases h:∃j,S.D z j=1
  · obtain ⟨j,hj⟩:=h
    exact (shallow_face hd hi hj).shallow hj hd (by omega)
  exact S.boundary z (sits_two hd) (fun j=>by
    have hj:S.D z j≠1:=fun hj=>h ⟨_,hj⟩
    have := hd j;omega) i hi

end Oda.Concrete.Smooth

