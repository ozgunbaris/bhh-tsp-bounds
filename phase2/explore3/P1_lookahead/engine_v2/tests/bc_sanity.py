"""NUMBA_BOUNDSCHECK sanity: an njit function that reads past the end of an array must raise IndexError."""
import os
import numpy as np
from numba import njit


@njit
def past_end(a):
    return a[a.shape[0]]


try:
    past_end(np.zeros(3))
    print('BOUNDSCHECK OFF: no IndexError (NUMBA_BOUNDSCHECK=%r)' % os.environ.get('NUMBA_BOUNDSCHECK'))
except IndexError as e:
    print('BOUNDSCHECK ON: IndexError raised (%s), NUMBA_BOUNDSCHECK=%r' % (e, os.environ.get('NUMBA_BOUNDSCHECK')))
