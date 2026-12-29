module

public import EntropyAnnealing.Gibbs
public import EntropyAnnealing.KLMeasurable
public import EntropyAnnealing.Tilted
public import EntropyAnnealing.BddFunctions
public import EntropyAnnealing.Policy
public import EntropyAnnealing.GlobalODE
public import EntropyAnnealing.Model
public import EntropyAnnealing.Flow
public import EntropyAnnealing.Decrease
public import EntropyAnnealing.Continuity
public import EntropyAnnealing.HJB
public import EntropyAnnealing.ErrorBound
public import EntropyAnnealing.Bias
public import EntropyAnnealing.Annealing
public import EntropyAnnealing.Laplace
public import EntropyAnnealing.Setting
public import EntropyAnnealing.Analytic
public import EntropyAnnealing.ExitTime
public import EntropyAnnealing.Diffusion
public import EntropyAnnealing.Main

/-!
# Entropy annealing for policy mirror descent in continuous time and space

The results of the paper are in `EntropyAnnealing.Main`. They have two hypotheses, `EllipticTheory`
(see `EntropyAnnealing.Setting`) and `ControlProblem.ItoKrylov` (see `EntropyAnnealing.Diffusion`),
which are theorems in the literature and which are not proved here.
-/
