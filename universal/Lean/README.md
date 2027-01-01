# Universal Poisson maps, joint construction v1

Use Lean 4.37.1 and the pinned mathlib commit. In this directory run

    lake update
    lake exe cache get
    lake --wfail build UniversalPoisson
    lake env lean -j1 -DwarningAsError=true Check.lean

There are 245 axiom reports. Exactly one should be axiom-free and 244
should mention only propext, Classical.choice and Quot.sound.
The entry point is UniversalPoisson.Local.sharp_rain in SharpRain.lean.
For a given family of homogeneous Poisson laws in dimension d >= 1,
a single Borel map takes every positive source rate to a fixed positive
target rate. It has a jointly Borel choice of inverse. The inverse
identities are almost sure at each individual rate.

Theorem 1.1 checks full Euclidean equivariance for each isometry in
both directions, together with a forward finite window for every
bounded observation. At a good input the finite window allows arbitrary
exterior completions. See Assembled.lean, AbsLocal.lean, ProductLocal.lean,
TreeMatch.lean and FiniteCompletion.lean. Laws are parametrized by an
arbitrary family satisfying the homogeneous Poisson count law.

Local.sharp proves the theorem on the coding radius (label thm:radius),
including the upper estimate for the Borel radius and the lower
estimate for all Borel predictors and all a.s. equal versions.
See RadiusUpper.lean, ThreatLower.lean, Risk.lean and LossLower.lean.
Theorem Local.sharp_rain supplies the very same forward map, an
adjoining map, an absorption map, and a Borel space-time decoder.
Local.Coupling in AbsRain.lean gives the Poisson law with intensity
dx dt on t > 0, independence from the output chart, and recovery
of the first component entering the absorption step for each fixed
positive time. It makes no nesting claim for the raw input before
adjoining a second process. See TreeIncrement.lean for independence
of increments and RecoverRain.lean for recovery at rational times.
The finite cloud modules ExpTerms, ProcessLaw and CloudAvoid are
shared with the other Poisson projects.
The two Euclidean negative results are in Euclidean.lean.
