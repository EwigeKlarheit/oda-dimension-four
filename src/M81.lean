import M80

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

def Loud (S:Smooth V I) (i:I) (F:Tone):= ∃x:L4,S.row i x=0 ∧ F x≠0

def FreeTone (S:Smooth V I) (i:I) (U Q W:Tone) :=
  ¬ ∃a b:ℝ,∀x,S.row i x=0 → W x = a*U x+b*Q x

def asTone (p:L4→+ℤ):Tone:=(Int.castAddHom ℝ).comp p
theorem asTone_at (p:L4→+ℤ) (d:L4):asTone p d=(p d:ℝ):=rfl

theorem free_choice (S:Smooth V I) (i:I) (U Q:Tone): ∃W,S.FreeTone i U Q W:=by
  obtain ⟨v,j,h,k,M⟩:=S.basis_at i
  by_contra! ha
  unfold FreeTone at ha
  have hb (l:I): ∃a b:ℝ,∀x,S.row i x=0 → asTone (S.row l) x=a*U x+b*Q x:=by
    by_contra hs
    exact ha (asTone (S.row l)) hs
  obtain ⟨a,b,hj⟩:=hb j
  obtain ⟨c,d,hh⟩:=hb h
  obtain ⟨e,f,hk⟩:=hb k
  let m:=fun l m:I=>asTone (S.row l) (S.step v m)
  have gel:m j j*(m h h*m k k-m h k*m k h)-m j h*(m h j*m k k-m h k*m k j)+
      m j k*(m h j*m k h-m h h*m k j)=0:=by
    unfold m
    simp only [hj _ (S.coeff_zero M.i0 M.ij),hj _ (S.coeff_zero M.i0 M.ih),hj _ (S.coeff_zero M.i0 M.ik),
               hh _ (S.coeff_zero M.i0 M.ij),hh _ (S.coeff_zero M.i0 M.ih),hh _ (S.coeff_zero M.i0 M.ik),
               hk _ (S.coeff_zero M.i0 M.ij),hk _ (S.coeff_zero M.i0 M.ih),hk _ (S.coeff_zero M.i0 M.ik)]
    ring
  norm_num [m,asTone_at,S.coeff_unit M.j0,S.coeff_unit M.h0,S.coeff_unit M.k0,
    S.coeff_zero M.j0 M.jh,S.coeff_zero M.j0 M.jk,S.coeff_zero M.h0 M.jh.symm,
    S.coeff_zero M.h0 M.hk,S.coeff_zero M.k0 M.jk.symm,S.coeff_zero M.k0 M.hk.symm] at gel

end Oda.Concrete.Smooth

