import M90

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

def Walk (S:Smooth V I) (i j:I) (d:L4) := S.row i d=0 ∧ S.row j d=0

omit [Fintype I] in
theorem plank_delta (hx:x∈S.plank i j t m) (hy:y∈S.plank i j t m):S.Walk i j (x-y):=by
  have h₁:=hx.2;have h₂:=hy.2
  unfold Walk;rw[map_sub,map_sub];unfold sl at h₁ h₂;constructor <;>omega

omit [Fintype I] in
theorem Walk.neg (H:S.Walk i j d):S.Walk i j (-d):=by
  unfold Walk;rw[map_neg,map_neg,H.1,H.2,neg_zero];exact ⟨rfl,rfl⟩

namespace Board
variable (M:S.Board v i j h k)
include M

theorem duo_pitch (H:S.Walk i j d) (U:Tone) :
    U d=(-S.row h d:ℤ)*U (S.step v h)+(-S.row k d:ℤ)*U (S.step v k):=by
  have he:=congrArg U (M.to_int ((mem_int _ _ _ _).mpr H))
  rw[map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at he
  exact he

theorem rank_two (H:S.Walk i j d) (H':S.Walk i j e) (H'':S.Walk i j f) (U F G:Tone):
    U d*(F e*G f-F f*G e) - U e*(F d*G f-F f*G d) + U f*(F d*G e-F e*G d)=0:=by
  rw[M.duo_pitch H U,M.duo_pitch H F,M.duo_pitch H G,
    M.duo_pitch H' U,M.duo_pitch H' F,M.duo_pitch H' G,
    M.duo_pitch H'' U,M.duo_pitch H'' F,M.duo_pitch H'' G]
  ring

end Board

end Oda.Concrete.Smooth

