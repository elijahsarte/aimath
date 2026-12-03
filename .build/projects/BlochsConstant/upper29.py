"""Exact tighter central radius, matrix coefficients and conditional gain."""
from fractions import Fraction as Q
from three_shear15 import geometry,AG,S
R=Q(467,2000);T=Q(184,10**6);K=Q(3000001,10**6);SHAPE=Q(1125001,10**6);LOG=Q(73,50);GAIN=Q(1856,10**10);UP=Q('0.471861565876')
def check():
 assert __debug__
 assert S(1)<=S(Q(5,2),Q(3,2))<=S(((1+R*R)/(2*R))**2)
 assert (1+LOG/256)**256>=1/R
 g=geometry(T,K,SHAPE);gain=Q(2022,10**6)*T-(K*LOG+SHAPE)*T*T
 assert gain>=GAIN>0 and AG/(1+GAIN)<UP<Q('0.471861567103')
 return {**g,'central_radius':str(R),'t':str(T),'log_upper':str(LOG),'gain_exact':str(gain),'candidate':str(UP),'scalar_enclosure':float(AG/(1+GAIN))}
if __name__=='__main__':print(check())
