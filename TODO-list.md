### Normalizer (configuration options)

We need configuration options in the normalizer. The problem is that it may not terminate for ill-typed terms. 
So, it would be nice to have options to control its behavior: maximum depth, maximum number of steps, etc.

We should also optionally have a set of definitions that can be unfolded in the normalizer. This is more flexible than the default opaque flag.

