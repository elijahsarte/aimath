"""OpenAI Codex. Uniform radial projection range from complex derivative supports."""
from inverse_slope_disks import verify,Q,R

ROWS=(939280,800484,0,-6798,0,137789,304852,323084,13505,137789,-304852,
      323084,-13505,499436,414373,26014,11349,499436,-414373,26014,-11349,
      377315,544968,7446,782,377315,-544968,7446,-782,748655,219425,923,8616,
      748655,-219425,923,-8616,673332,383201,3949,2712,673332,-383201,3949,
      -2712,224553,501066,815,-89,224553,-501066,815,89,-173107,434968,54,10,
      -173107,-434968,54,-10)
CENTER=Q('.55164')
P0=Q('.12604')


def bounds():
    assert __debug__ and R==Q('.59')
    lo=R-verify(ROWS,degree=0)
    n=30
    hi=sum(R**(2*k+1)/(2*k+1) for k in range(n))
    hi+=R**(2*n+1)/((2*n+1)*(1-R*R))
    assert CENTER-P0<lo<hi<CENTER+P0
    print('projection range in trillionths',lo*10**12//1,hi*10**12//1+1)
    return lo,hi


if __name__=='__main__':
    bounds()
