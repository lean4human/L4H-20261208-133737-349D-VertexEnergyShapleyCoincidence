import Mathlib.Analysis.Matrix.Order
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Nat.Factorial.Basic

open scoped BigOperators MatrixOrder

/-- The matrix absolute value of the adjacency matrix, the positive
semidefinite square root of its adjoint times itself. -/
noncomputable def ArizmendiCoincidence.absAdj {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℝ :=
  let A := @SimpleGraph.adjMatrix ℝ V G (fun i j => Classical.propDecidable (G.Adj i j)) _ _
  CFC.sqrt (A.conjTranspose * A)

/-- Definition 2.1: the diagonal of the adjacency matrix absolute value. -/
noncomputable def ArizmendiCoincidence.vertexEnergy {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) : ℝ :=
  (absAdj G) i i

/-- Definition 3.1: the energy of the induced subgraph, given by the
trace of its adjacency matrix absolute value. -/
noncomputable def ArizmendiCoincidence.worth {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : ℝ :=
  (absAdj (G.induce (S : Set V))).trace

/-- Section 2.4: the factorial-weighted marginal contributions over
all subsets of the other vertices. -/
noncomputable def ArizmendiCoincidence.shapley {V : Type} [Fintype V] [DecidableEq V]
    (w : Finset V → ℝ) (i : V) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    ((Nat.factorial S.card : ℝ) *
      (Nat.factorial (Fintype.card V - S.card - 1) : ℝ) /
      (Nat.factorial (Fintype.card V) : ℝ)) * (w (insert i S) - w S)

/-- Arizmendi–Arizmendi, arXiv:2012.14114v2, §3.2, pp. 7–8. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (i : Fin n),
    ArizmendiCoincidence.vertexEnergy G i =
      ArizmendiCoincidence.shapley (ArizmendiCoincidence.worth G) i
