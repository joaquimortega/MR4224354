# Vendored code

The folder `BeurlingLandau/` is copied without changes from the formalization of J. Ortega-Cerdà and B. Pridhnani, *Beurling–Landau's density on compact manifolds*, J. Funct. Anal. 263 (2012) (MR2956935), https://github.com/joaquimortega/MR2956935, commit `2b00a27`, Apache 2.0, by the same author. Namespace `BL`.

Only the 13 files that `VasersteinUncertainty/KernelEstimate.lean` needs are copied: spectral systems, the Fourier representation of the multipliers, the finite propagation speed of `cos (t √(-Δ))`, the mean value inequality for the heat equation, and the decay of the spectral kernels that follows from them (`BL.SpectralSystem.kernel_decay_of_propagation`). The file `BeurlingLandau.lean` only lists the imports.
