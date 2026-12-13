import M133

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

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}


def scion (S:Smooth V I) (v:V) (i j k:I) (t:ℤ):L4:=
  S.firstSite v i+S.step v j+t • S.step v k

omit [Fintype I] in
theorem Board.bud (M:S.Board v i j h k) (t:ℤ) :
    S.sl i (S.scion v i j k t)=1 ∧ S.sl j (S.scion v i j k t)=1 ∧
    S.sl h (S.scion v i j k t)=0 ∧ S.sl k (S.scion v i j k t)=t:=by
  unfold scion
  simp only [sl_shift]
  simp only [sl_add,S.first_main M.i0,S.first_kept M.j0 M.ij.symm,
    S.first_kept M.h0 M.ih.symm,S.first_kept M.k0 M.ik.symm,
    S.coeff_zero M.i0 M.ij,S.coeff_zero M.i0 M.ik,S.coeff_unit M.j0,S.coeff_zero M.j0 M.jk,
    S.coeff_zero M.h0 M.jh.symm,S.coeff_zero M.h0 M.hk,S.coeff_zero M.k0 M.jk.symm,S.coeff_unit M.k0]
  constructor
  · ring
  constructor
  · ring
  constructor <;>ring

theorem Triangle.scion_in (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c) (ht:0≤t) (hc:t≤c):
    S.scion v i j k t∈S.plank i j 1 1:=
  ⟨(Y.swap.near ht hc).1,(Y.frame.bud _).1,(Y.frame.bud _).2.1⟩

theorem Triangle.scion_sign (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c)
    (H:Rise (S.plank i j 0 0) U r) (K:Rise (S.plank i j 1 0) U s)
    (O:Orders (S.shelf i j 0) U r F) (P:Orders (S.shelf i j 1) U s (-F)) (hc:1≤c) (ht:t=0 ∨ t=1):
    U (S.firstSite v i)≤s ↔ U (S.scion v i j k t)≤s:=by
  have he:=Y.side_sign H K O P hc
  rcases ht with rfl|rfl
  · simpa [scion] using he.1
  simpa [scion] using he.2

end Oda.Concrete.Smooth

